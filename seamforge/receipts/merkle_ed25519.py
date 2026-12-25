"""Pure-stdlib RFC 8032 Ed25519 signing + RFC 6962 SHA-256 Merkle tree sealing.

Provides deterministic, tamper-evident cryptographic receipts for SeamForge
benchmark ledgers, Lean 4 compilation certificates, salvage ledgers, and
prospective pre-commitment manifests with zero external crypto dependencies.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
from typing import Any, Sequence

# ---------------------------------------------------------------------------
# RFC 8032 Section 5.1: Pure-Python Ed25519 over twisted Edwards25519
# ---------------------------------------------------------------------------

_P = (1 << 255) - 19
_L = (1 << 252) + 27742317777372353535851937790883648493
_D = (-121665 * pow(121666, _P - 2, _P)) % _P
_I = pow(2, (_P - 1) // 4, _P)


def _recover_x(y: int, sign: int) -> int:
    if y >= _P:
        raise ValueError("Non-canonical y coordinate (>= p)")
    y2 = (y * y) % _P
    u = (y2 - 1) % _P
    v = (_D * y2 + 1) % _P
    v3 = pow(v, 3, _P)
    v7 = (v3 * v3 * v) % _P
    x = (u * v3 * pow((u * v7) % _P, (_P - 5) // 8, _P)) % _P
    vx2 = (v * x * x) % _P
    if vx2 == u:
        pass
    elif vx2 == (-u) % _P:
        x = (x * _I) % _P
    else:
        raise ValueError("Point does not lie on Ed25519 curve")
    if x == 0 and sign == 1:
        raise ValueError("Non-canonical zero x with sign bit 1")
    if (x & 1) != sign:
        x = (_P - x) % _P
    return x


_BY = (4 * pow(5, _P - 2, _P)) % _P
_BX = _recover_x(_BY, 0)
_BASE_POINT = (_BX, _BY, 1, (_BX * _BY) % _P)
_IDENTITY = (0, 1, 1, 0)

Point = tuple[int, int, int, int]


def _point_add(p1: Point, p2: Point) -> Point:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % _P
    b = ((y1 + x1) * (y2 + x2)) % _P
    c = (t1 * 2 * _D * t2) % _P
    d = (z1 * 2 * z2) % _P
    e = (b - a) % _P
    f = (d - c) % _P
    g = (d + c) % _P
    h = (b + a) % _P
    return (
        (e * f) % _P,
        (g * h) % _P,
        (f * g) % _P,
        (e * h) % _P,
    )


def _point_mul(scalar: int, point: Point) -> Point:
    acc = _IDENTITY
    addend = point
    s = scalar
    while s > 0:
        if s & 1:
            acc = _point_add(acc, addend)
        addend = _point_add(addend, addend)
        s >>= 1
    return acc


def _point_equal(p1: Point, p2: Point) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return ((x1 * z2 - x2 * z1) % _P == 0) and ((y1 * z2 - y2 * z1) % _P == 0)


def _point_compress(point: Point) -> bytes:
    x, y, z, _ = point
    zinv = pow(z, _P - 2, _P)
    ax = (x * zinv) % _P
    ay = (y * zinv) % _P
    encoded = ay | ((ax & 1) << 255)
    return encoded.to_bytes(32, "little")


def _point_decompress(data: bytes) -> Point:
    if len(data) != 32:
        raise ValueError(f"Expected 32-byte compressed point, got {len(data)}")
    raw = int.from_bytes(data, "little")
    y = raw & ((1 << 255) - 1)
    sign = (raw >> 255) & 1
    x = _recover_x(y, sign)
    return (x, y, 1, (x * y) % _P)


def _expand_secret(private_seed: bytes) -> tuple[int, bytes]:
    if len(private_seed) != 32:
        raise ValueError(f"Ed25519 private seed must be 32 bytes, got {len(private_seed)}")
    digest = hashlib.sha512(private_seed).digest()
    a = int.from_bytes(digest[:32], "little")
    a &= (1 << 254) - 8
    a |= 1 << 254
    return a, digest[32:]


def ed25519_public_key(private_seed: bytes) -> bytes:
    """Derive 32-byte RFC 8032 Ed25519 public key from a 32-byte private seed."""
    a, _ = _expand_secret(private_seed)
    return _point_compress(_point_mul(a, _BASE_POINT))


def ed25519_sign(private_seed: bytes, message: bytes) -> bytes:
    """Compute deterministic 64-byte RFC 8032 Ed25519 signature."""
    a, prefix = _expand_secret(private_seed)
    pub = _point_compress(_point_mul(a, _BASE_POINT))
    r = int.from_bytes(hashlib.sha512(prefix + message).digest(), "little") % _L
    r_bytes = _point_compress(_point_mul(r, _BASE_POINT))
    k = int.from_bytes(hashlib.sha512(r_bytes + pub + message).digest(), "little") % _L
    s = (r + k * a) % _L
    return r_bytes + s.to_bytes(32, "little")


def ed25519_verify(public_key: bytes, message: bytes, signature: bytes) -> bool:
    """Verify a 64-byte RFC 8032 Ed25519 signature with strict canonical checks."""
    if len(public_key) != 32 or len(signature) != 64:
        return False
    try:
        a_pt = _point_decompress(public_key)
        r_bytes = signature[:32]
        r_pt = _point_decompress(r_bytes)
    except ValueError:
        return False
    s = int.from_bytes(signature[32:], "little")
    if s >= _L:
        return False
    k = int.from_bytes(hashlib.sha512(r_bytes + public_key + message).digest(), "little") % _L
    lhs = _point_mul(8, _point_mul(s, _BASE_POINT))
    rhs = _point_mul(8, _point_add(r_pt, _point_mul(k, a_pt)))
    return _point_equal(lhs, rhs)


@dataclass(frozen=True)
class Ed25519KeyPair:
    """Immutable Ed25519 signing/verification keypair."""

    private_seed: bytes
    public_key: bytes
    key_id: str = "seamforge-ed25519-v1"

    @classmethod
    def generate(cls, seed: bytes | str | None = None, key_id: str = "seamforge-ed25519-v1") -> "Ed25519KeyPair":
        if seed is None:
            raw_seed = os.urandom(32)
        elif isinstance(seed, str):
            raw_seed = hashlib.sha256(seed.encode("utf-8")).digest()
        else:
            raw_seed = seed if len(seed) == 32 else hashlib.sha256(seed).digest()
        return cls(private_seed=raw_seed, public_key=ed25519_public_key(raw_seed), key_id=key_id)

    @classmethod
    def from_private_hex(cls, private_hex: str, key_id: str = "seamforge-ed25519-v1") -> "Ed25519KeyPair":
        raw_seed = bytes.fromhex(private_hex)
        return cls(private_seed=raw_seed, public_key=ed25519_public_key(raw_seed), key_id=key_id)

    @property
    def private_hex(self) -> str:
        return self.private_seed.hex()

    @property
    def public_hex(self) -> str:
        return self.public_key.hex()

    def sign(self, message: bytes) -> bytes:
        return ed25519_sign(self.private_seed, message)

    def verify(self, message: bytes, signature: bytes) -> bool:
        return ed25519_verify(self.public_key, message, signature)


# ---------------------------------------------------------------------------
# RFC 6962 Section 2.1: SHA-256 Merkle Tree Hash & Audit Inclusion Proofs
# ---------------------------------------------------------------------------

def sha256_hex(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def merkle_leaf_hash(data: bytes) -> bytes:
    """RFC 6962 leaf hash: SHA256(0x00 || data)."""
    return hashlib.sha256(b"\x00" + data).digest()


def merkle_node_hash(left: bytes, right: bytes) -> bytes:
    """RFC 6962 interior node hash: SHA256(0x01 || left || right)."""
    return hashlib.sha256(b"\x01" + left + right).digest()


def _largest_power_of_two_less_than(n: int) -> int:
    if n <= 1:
        return 0
    return 1 << ((n - 1).bit_length() - 1)


def compute_merkle_root(leaves: Sequence[bytes]) -> bytes:
    """Compute the RFC 6962 Merkle Tree Hash (MTH) over raw leaf payloads."""
    n = len(leaves)
    if n == 0:
        return hashlib.sha256(b"").digest()
    if n == 1:
        return merkle_leaf_hash(leaves[0])
    k = _largest_power_of_two_less_than(n)
    left = compute_merkle_root(leaves[:k])
    right = compute_merkle_root(leaves[k:])
    return merkle_node_hash(left, right)


def _audit_path_recursive(index: int, leaves: Sequence[bytes]) -> list[dict[str, str]]:
    n = len(leaves)
    if n <= 1:
        return []
    k = _largest_power_of_two_less_than(n)
    if index < k:
        path = _audit_path_recursive(index, leaves[:k])
        sibling = compute_merkle_root(leaves[k:])
        path.append({"side": "right", "hash_hex": sibling.hex()})
        return path
    path = _audit_path_recursive(index - k, leaves[k:])
    sibling = compute_merkle_root(leaves[:k])
    path.append({"side": "left", "hash_hex": sibling.hex()})
    return path


def compute_merkle_proof(leaves: Sequence[bytes], index: int) -> list[dict[str, str]]:
    """Compute RFC 6962 Merkle inclusion proof for leaf at `index`."""
    if not (0 <= index < len(leaves)):
        raise IndexError(f"Leaf index {index} out of range for {len(leaves)} leaves")
    return _audit_path_recursive(index, leaves)


def verify_merkle_proof(
    leaf_data: bytes,
    index: int,
    tree_size: int,
    proof: Sequence[dict[str, str]],
    expected_root: bytes,
) -> bool:
    """Verify an RFC 6962 inclusion proof against `expected_root`."""
    if tree_size <= 0 or not (0 <= index < tree_size):
        return False
    cur = merkle_leaf_hash(leaf_data)
    for step in proof:
        side = step.get("side")
        sib = bytes.fromhex(step["hash_hex"])
        if side == "right":
            cur = merkle_node_hash(cur, sib)
        elif side == "left":
            cur = merkle_node_hash(sib, cur)
        else:
            return False
    return cur == expected_root


# ---------------------------------------------------------------------------
# Canonical Serialization & Receipt Sealing / Offline Verification
# ---------------------------------------------------------------------------

_RECEIPT_DOMAIN_SEP = b"SEAMFORGE-RECEIPT-V1\n"


def canonical_json_bytes(obj: Any) -> bytes:
    """Deterministic ASCII canonical JSON (rejects NaN/Infinity)."""
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def _coerce_leaf_bytes(item: Any) -> bytes:
    if isinstance(item, bytes):
        return item
    if isinstance(item, str):
        return item.encode("utf-8")
    return canonical_json_bytes(item)


def _derive_payload_leaves(payload: Any) -> list[bytes]:
    if isinstance(payload, dict):
        return [
            canonical_json_bytes({"k": k, "v": payload[k]})
            for k in sorted(payload.keys())
        ]
    if isinstance(payload, list):
        return [_coerce_leaf_bytes(x) for x in payload]
    return [canonical_json_bytes(payload)]


def _signing_preimage(header: dict[str, Any]) -> bytes:
    unsigned = {
        k: v
        for k, v in header.items()
        if k not in {"signature_hex", "raw_json_sha256"}
    }
    return _RECEIPT_DOMAIN_SEP + canonical_json_bytes(unsigned)


@dataclass
class VerificationReport:
    """Result of deterministic offline receipt verification."""

    valid: bool
    errors: list[str] = field(default_factory=list)
    artifact_type: str = ""
    key_id: str = ""
    public_key_hex: str = ""
    payload_sha256: str = ""
    merkle_root_hex: str = ""
    leaf_count: int = 0
    timestamp_utc: str = ""

    def to_dict(self) -> dict[str, Any]:
        return {
            "valid": self.valid,
            "errors": list(self.errors),
            "artifact_type": self.artifact_type,
            "key_id": self.key_id,
            "public_key_hex": self.public_key_hex,
            "payload_sha256": self.payload_sha256,
            "merkle_root_hex": self.merkle_root_hex,
            "leaf_count": self.leaf_count,
            "timestamp_utc": self.timestamp_utc,
        }


def seal_document(
    payload: dict[str, Any],
    *,
    leaves: Sequence[Any] | None = None,
    key_pair: Ed25519KeyPair | None = None,
    key_id: str = "seamforge-ed25519-v1",
    artifact_type: str = "seamforge_artifact",
    extra_metadata: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Seal a JSON-serializable payload with RFC 6962 Merkle root + RFC 8032 Ed25519."""
    kp = key_pair or Ed25519KeyPair.generate(key_id=key_id)
    payload_bytes = canonical_json_bytes(payload)
    payload_hash = sha256_hex(payload_bytes)
    leaf_bytes = (
        [_coerce_leaf_bytes(x) for x in leaves]
        if leaves is not None
        else _derive_payload_leaves(payload)
    )
    merkle_root = compute_merkle_root(leaf_bytes).hex()
    ts = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    receipt: dict[str, Any] = {
        "schema_version": "seamforge.receipt.v1",
        "artifact_type": artifact_type,
        "rfc8032_scheme": "Ed25519",
        "rfc6962_hash": "SHA-256",
        "key_id": kp.key_id,
        "public_key_hex": kp.public_hex,
        "timestamp_utc": ts,
        "payload_sha256": payload_hash,
        "merkle_root_hex": merkle_root,
        "leaf_count": len(leaf_bytes),
        "external_leaves": leaves is not None,
    }
    if extra_metadata:
        receipt["metadata"] = extra_metadata

    sig = kp.sign(_signing_preimage(receipt))
    receipt["signature_hex"] = sig.hex()

    return {
        "payload": payload,
        "receipt": receipt,
    }


def verify_document(
    document: dict[str, Any],
    *,
    leaves: Sequence[Any] | None = None,
    expected_public_key_hex: str | None = None,
) -> VerificationReport:
    """Deterministically verify a sealed SeamForge receipt document offline."""
    errors: list[str] = []
    if not isinstance(document, dict) or "payload" not in document or "receipt" not in document:
        return VerificationReport(valid=False, errors=["Document must contain 'payload' and 'receipt' keys"])

    payload = document["payload"]
    receipt = document["receipt"]
    if not isinstance(receipt, dict):
        return VerificationReport(valid=False, errors=["'receipt' must be a JSON object"])

    required_keys = [
        "schema_version",
        "artifact_type",
        "rfc8032_scheme",
        "rfc6962_hash",
        "key_id",
        "public_key_hex",
        "timestamp_utc",
        "payload_sha256",
        "merkle_root_hex",
        "leaf_count",
        "signature_hex",
    ]
    for k in required_keys:
        if k not in receipt:
            errors.append(f"Missing required receipt key: {k}")

    if errors:
        return VerificationReport(valid=False, errors=errors)

    if receipt["schema_version"] != "seamforge.receipt.v1":
        errors.append(f"Unsupported schema_version: {receipt['schema_version']}")
    if receipt["rfc8032_scheme"] != "Ed25519":
        errors.append(f"Unsupported signing scheme: {receipt['rfc8032_scheme']}")
    if receipt["rfc6962_hash"] != "SHA-256":
        errors.append(f"Unsupported Merkle hash: {receipt['rfc6962_hash']}")

    # 1. Recompute canonical payload SHA-256
    try:
        actual_payload_hash = sha256_hex(canonical_json_bytes(payload))
    except Exception as exc:
        return VerificationReport(valid=False, errors=[f"Payload canonicalization failed: {exc}"])
    if actual_payload_hash != receipt["payload_sha256"]:
        errors.append(
            f"Payload SHA-256 mismatch: expected {receipt['payload_sha256']}, got {actual_payload_hash}"
        )

    # 2. Recompute RFC 6962 Merkle root
    leaves_resolved = False
    if leaves is not None:
        leaf_bytes = [_coerce_leaf_bytes(x) for x in leaves]
        leaves_resolved = True
    elif (
        receipt.get("external_leaves", False)
        and receipt.get("artifact_type") == "prospective_precommit"
        and isinstance(payload, dict)
        and isinstance(payload.get("points"), list)
    ):
        leaf_bytes = [_coerce_leaf_bytes(x) for x in payload["points"]]
        leaves_resolved = True
    elif receipt.get("external_leaves", False):
        errors.append("Receipt requires external leaves for Merkle verification, but none were provided")
        leaf_bytes = []
    else:
        leaf_bytes = _derive_payload_leaves(payload)
        leaves_resolved = True

    if leaves_resolved:
        if len(leaf_bytes) != receipt["leaf_count"]:
            errors.append(f"Leaf count mismatch: expected {receipt['leaf_count']}, got {len(leaf_bytes)}")
        actual_root = compute_merkle_root(leaf_bytes).hex()
        if actual_root != receipt["merkle_root_hex"]:
            errors.append(
                f"Merkle root mismatch: expected {receipt['merkle_root_hex']}, got {actual_root}"
            )
    else:
        actual_root = ""

    # 3. Verify public key pinning (if provided) and Ed25519 signature
    pub_hex = receipt["public_key_hex"]
    if expected_public_key_hex is not None and pub_hex != expected_public_key_hex:
        errors.append(f"Public key mismatch: expected {expected_public_key_hex}, got {pub_hex}")

    try:
        pub_bytes = bytes.fromhex(pub_hex)
        sig_bytes = bytes.fromhex(receipt["signature_hex"])
        sig_ok = ed25519_verify(pub_bytes, _signing_preimage(receipt), sig_bytes)
    except Exception as exc:
        sig_ok = False
        errors.append(f"Ed25519 decode error: {exc}")

    if not sig_ok:
        errors.append("Ed25519 signature verification failed")

    return VerificationReport(
        valid=len(errors) == 0,
        errors=errors,
        artifact_type=str(receipt.get("artifact_type", "")),
        key_id=str(receipt.get("key_id", "")),
        public_key_hex=str(pub_hex),
        payload_sha256=actual_payload_hash,
        merkle_root_hex=actual_root,
        leaf_count=int(receipt.get("leaf_count", 0)),
        timestamp_utc=str(receipt.get("timestamp_utc", "")),
    )


def seal_file(
    payload: dict[str, Any],
    output_path: str | Path,
    *,
    leaves: Sequence[Any] | None = None,
    key_pair: Ed25519KeyPair | None = None,
    key_id: str = "seamforge-ed25519-v1",
    artifact_type: str = "seamforge_artifact",
    extra_metadata: dict[str, Any] | None = None,
) -> dict[str, Any]:
    """Seal `payload` and write canonical pretty-printed JSON to `output_path`."""
    out = Path(output_path)
    out.parent.mkdir(parents=True, exist_ok=True)
    sealed = seal_document(
        payload,
        leaves=leaves,
        key_pair=key_pair,
        key_id=key_id,
        artifact_type=artifact_type,
        extra_metadata=extra_metadata,
    )
    raw = json.dumps(sealed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n"
    out.write_text(raw, encoding="utf-8")
    return sealed


def seal_jsonl_ledger(
    jsonl_path: str | Path,
    receipt_path: str | Path | None = None,
    *,
    key_pair: Ed25519KeyPair | None = None,
    key_id: str = "seamforge-salvage-v1",
) -> dict[str, Any]:
    """Seal an append-only JSONL ledger file into an Ed25519 + RFC 6962 Merkle receipt."""
    src = Path(jsonl_path)
    raw_bytes = src.read_bytes()
    lines = [line for line in raw_bytes.splitlines() if line.strip()]
    parsed_records = [json.loads(line.decode("utf-8")) for line in lines]

    payload = {
        "ledger_filename": src.name,
        "line_count": len(lines),
        "raw_file_sha256": sha256_hex(raw_bytes),
        "first_entry_sha256": parsed_records[0].get("entry_sha256") if parsed_records else None,
        "last_entry_sha256": parsed_records[-1].get("entry_sha256") if parsed_records else None,
    }
    sealed = seal_document(
        payload,
        leaves=lines,
        key_pair=key_pair,
        key_id=key_id,
        artifact_type="salvage_ledger_receipt",
    )
    if receipt_path is not None:
        out = Path(receipt_path)
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(
            json.dumps(sealed, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n",
            encoding="utf-8",
        )
    return sealed


def verify_jsonl_ledger(
    jsonl_path: str | Path,
    receipt_path: str | Path,
    *,
    expected_public_key_hex: str | None = None,
) -> VerificationReport:
    """Verify an append-only JSONL ledger against its Ed25519 + Merkle receipt."""
    src = Path(jsonl_path)
    rcpt = Path(receipt_path)
    if not src.exists():
        return VerificationReport(valid=False, errors=[f"Ledger file not found: {src}"])
    if not rcpt.exists():
        return VerificationReport(valid=False, errors=[f"Receipt file not found: {rcpt}"])

    raw_bytes = src.read_bytes()
    lines = [line for line in raw_bytes.splitlines() if line.strip()]
    try:
        doc = json.loads(rcpt.read_text(encoding="utf-8"))
    except Exception as exc:
        return VerificationReport(valid=False, errors=[f"Receipt JSON parse error: {exc}"])

    report = verify_document(doc, leaves=lines, expected_public_key_hex=expected_public_key_hex)
    actual_file_hash = sha256_hex(raw_bytes)
    expected_file_hash = doc.get("payload", {}).get("raw_file_sha256")
    if expected_file_hash != actual_file_hash:
        report.valid = False
        report.errors.append(
            f"Raw JSONL SHA-256 mismatch: expected {expected_file_hash}, got {actual_file_hash}"
        )
    if doc.get("payload", {}).get("line_count") != len(lines):
        report.valid = False
        report.errors.append(
            f"Line count mismatch: expected {doc.get('payload', {}).get('line_count')}, got {len(lines)}"
        )
    return report


def verify_file(
    path: str | Path,
    *,
    expected_public_key_hex: str | None = None,
) -> VerificationReport:
    """Verify a sealed JSON receipt file (or JSONL ledger with sibling `.receipt.json`)."""
    p = Path(path)
    if not p.exists():
        return VerificationReport(valid=False, errors=[f"File not found: {p}"])
    if p.suffix == ".jsonl":
        sibling = p.with_suffix(".receipt.json")
        return verify_jsonl_ledger(p, sibling, expected_public_key_hex=expected_public_key_hex)
    try:
        raw = p.read_text(encoding="utf-8")
        doc = json.loads(raw)
    except Exception as exc:
        return VerificationReport(valid=False, errors=[f"JSON parse failed for {p}: {exc}"])
    if doc.get("receipt", {}).get("artifact_type") == "salvage_ledger_receipt":
        ledger_name = doc.get("payload", {}).get("ledger_filename")
        if ledger_name:
            ledger_path = p.parent / ledger_name
            if ledger_path.exists():
                return verify_jsonl_ledger(
                    ledger_path, p, expected_public_key_hex=expected_public_key_hex
                )
    return verify_document(doc, expected_public_key_hex=expected_public_key_hex)

"""Offline cryptographic & numerical integrity verification of all sealed v0.2 Arena artifacts."""

from __future__ import annotations

import json
from pathlib import Path

from seamforge.receipts.merkle_ed25519 import verify_file


def test_all_sealed_arena_artifacts_and_ledgers_verify_offline(repo_root: Path) -> None:
    """Verify every sealed JSON receipt, pre-commitment manifest, and append-only ledger in
    `benchmarks/results/` passes deterministic Ed25519 + RFC 6962 Merkle verification."""
    results_dir = repo_root / "benchmarks" / "results"
    report_md = repo_root / "benchmarks" / "ARENA_REPORT.md"
    assert results_dir.is_dir(), f"Missing {results_dir}"
    assert report_md.is_file(), f"Missing {report_md}"

    required_sealed = [
        "formalgen_seam_closure_sealed.json",
        "z3_unknown_ablation_sealed.json",
        "firewall_24_mutation_sealed.json",
        "coarse_mesh_quarantine_sealed.json",
        "arena_6arm_ood_sealed.json",
        "arena_master_manifest_sealed.json",
    ]
    for fname in required_sealed:
        fpath = results_dir / fname
        assert fpath.is_file(), f"Missing required sealed artifact {fname}"

    master = json.loads((results_dir / "arena_master_manifest_sealed.json").read_text(encoding="utf-8"))
    pinned_pubkey = master["receipt"]["public_key_hex"]

    targets = (
        sorted(results_dir.glob("*_sealed.json"))
        + sorted(results_dir.rglob("salvage_ledger.jsonl"))
        + sorted(results_dir.rglob("precommit_*.json"))
    )
    assert len(targets) >= 38, f"Expected >= 38 sealed v0.2 artifacts/ledgers, found {len(targets)}"

    for path in targets:
        rep = verify_file(path, expected_public_key_hex=pinned_pubkey)
        assert rep.valid, f"Receipt verification FAILED for {path}: {rep.errors}"

    # Verify v0.2 headline scores inside signed master manifest
    scores = master["payload"]["headline_scores"]
    assert scores["lean_total_theorems"] >= 60
    assert scores["lean_module_count"] == 7
    assert scores["z3_unknown_count"] == 7
    assert scores["z3_total_cases"] == 7
    assert scores["lean_ablation_proved"] == 7
    assert scores["firewall_attacks_caught"] == 24
    assert scores["firewall_total_attacks"] == 24
    assert scores["firewall_genuine_passed"] == 6
    assert scores["firewall_total_genuine"] == 6
    assert scores["firewall_false_positive_rate"] == 0.0
    assert scores["coarse_mesh_quarantined"] == 20
    assert scores["coarse_mesh_total"] == 20
    assert scores["core_4domain_armF_fp"] == 0.0
    assert scores["core_4domain_armF_recall"] == 1.0
    assert scores["all_5suite_ood_total"] == 96
    assert scores["all_5suite_armF_fp"] == 0.0
    assert scores["all_5suite_armF_recall"] == 1.0
    assert scores["all_5suite_armF_seq_success"] == 1.0
    assert scores["all_5suite_armF_calls"] < scores["all_5suite_armB_calls"]

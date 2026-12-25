"""Independent verification tests for SeamForge v0.2 Compiler, Salvage Ledger & Ed25519 Receipts.

Covers:
1. Buckingham-Pi dimensionless projection, scale invariance, and homogeneity gate.
2. Live ObstructionSynthesizer -> Lean 4.12.0 emission -> 5-Layer Firewall (`L_tech=1, L_cred=1`)
   + Z3 QF_NRA fast screening guard + SHA-256 pre-committed prospective validation on BOTH
   upgraded Thermo-Fluids (`>= 95%` SeqSucc hybrid polish) AND Domain 4 `qldpc_hooks`.
3. Append-only Salvage Ledger hash-chain integrity, quarantine isolation, consolidation,
   and Monotonic Non-Harm Regression Gate (both 0% regression pass AND harmful draft rejection).
4. Pure-stdlib RFC 8032 Ed25519 (official RFC 8032 Section 7.1 test vectors) + RFC 6962
   SHA-256 Merkle inclusion proofs + tamper rejection across JSON receipts, JSONL ledgers,
   prospective manifests, and `seamforge verify-receipts` CLI.
"""

from __future__ import annotations

import copy
import subprocess
import sys
from pathlib import Path

from seamforge.physics import (
    CoarseMeshFaultInjector,
    NonlinearPhotonicsOracle,
    QLDPCHookOracle,
    ThermoFluidsOracle,
)
from seamforge.receipts.merkle_ed25519 import (
    Ed25519KeyPair,
    compute_merkle_proof,
    compute_merkle_root,
    ed25519_public_key,
    ed25519_sign,
    ed25519_verify,
    seal_document,
    seal_file,
    verify_document,
    verify_file,
    verify_merkle_proof,
)
from seamforge.salvage.ledger import SalvageLedger
from seamforge.synthesis.buckingham import (
    check_dimensional_homogeneity,
    project_witness,
)
from seamforge.synthesis.compiler import CompilerArm, CompilerConfig, SeamForgeCompiler


def test_buckingham_pi_projection_and_dimensional_gate() -> None:
    """Verify scale-invariance of projected Pi groups and rejection of unitful/point-excision rules."""
    p1 = project_witness(
        "solid_mechanics",
        {"E_m_MPa": 44.7, "E_f_MPa": 20000.0, "l_mm": 5.0, "w_mm": 0.5, "ph_mm": 5.0, "c0": 0.6, "c_target": 1.0},
        targets={"sigma_ult_MPa": 7.9},
    )
    p2 = project_witness(
        "solid_mechanics",
        {"E_m_MPa": 447.0, "E_f_MPa": 200000.0, "l_mm": 50.0, "w_mm": 5.0, "ph_mm": 50.0, "c0": 0.6, "c_target": 1.0},
        targets={"sigma_ult_MPa": 79.0},
    )
    assert abs(p1.groups["Pi_mat"] - p2.groups["Pi_mat"]) < 1e-12
    assert abs(p1.groups["Pi_geom"] - p2.groups["Pi_geom"]) < 1e-12
    assert abs(p1.groups["Pi_nh_chord"] - p2.groups["Pi_nh_chord"]) < 1e-12

    ok, errs = check_dimensional_homogeneity(
        "solid_mechanics", ["Pi_mat", "Pi_geom", "chord_sq", "Pi_nh_chord"], "Pi_nh_chord <= 6/67"
    )
    assert ok and not errs

    ok_q, errs_q = check_dimensional_homogeneity("qldpc_hooks", ["Pi_hook"], "Pi_hook <= 1/50")
    assert ok_q and not errs_q

    bad_var, errs_v = check_dimensional_homogeneity("solid_mechanics", ["L", "E_m"], "L >= 250")
    assert not bad_var and len(errs_v) >= 2

    bad_exc, errs_e = check_dimensional_homogeneity("cantilever_beam", ["Pi_shear"], "Pi_shear != 0.2")
    assert not bad_exc and any("Point-exclusion" in e for e in errs_e)


def test_live_obstruction_synthesis_prospective_precommit_and_hybrid_polish(
    lean_dir: Path,
    tmp_path: Path,
    thermo_oracle: ThermoFluidsOracle,
) -> None:
    """Run real closed-loop synthesis -> live Lean 4 + 5-layer Firewall -> SHA-256 pre-committed
    prospective validation -> v0.2 Formal-Warm-Started Hybrid Polish on Thermo-Fluids."""
    kp = Ed25519KeyPair.generate(seed="pytest-thermo-v02", key_id="pytest-key")
    cfg = CompilerConfig(
        arm=CompilerArm.ARM_F,
        lean_dir=lean_dir,
        work_dir=tmp_path / "thermo_arm_f",
        verify_lean=True,
        run_vacq=True,
        run_prospective=True,
        run_sequential_synthesis=True,
        key_pair=kp,
    )
    res = SeamForgeCompiler(cfg).run_arm(thermo_oracle)

    assert len(res.synthesized_obstructions) >= 1
    obs = res.synthesized_obstructions[0]
    fw = obs["firewall"]
    assert fw["passed"] and fw["lean_compiled"] and fw["axioms_clean"]
    assert fw["z3_phase1_sat"] and fw["z3_phase2_unsat"]
    assert fw["vacq_rejected"] and fw["junk_linter_clean"]
    assert fw["l_tech"] == 1.0 and fw["l_cred"] == 1.0
    assert Path(obs["lean_file_path"]).exists()

    assert len(res.prospective_validations) >= 1
    pv = res.prospective_validations[-1]
    assert pv["passed"] and pv["precommit_hash_verified"]
    assert len(pv["precommit_sha256"]) == 64
    assert pv["manifest_path"] is not None
    assert verify_file(pv["manifest_path"]).valid

    assert len(res.non_harm_checks) >= 1
    assert res.non_harm_checks[-1]["passed"] and res.non_harm_checks[-1]["regression_rate"] == 0.0

    # v0.2 upgraded thermo_fluids hybrid polish achieves 0% FP, 100% Recall, >=95% SeqSucc!
    assert res.ood_false_pass_rate == 0.0
    assert res.ood_feasible_recall == 1.0
    assert res.sequential_success_rate >= 0.95
    assert res.sealed_receipt is not None and verify_document(res.sealed_receipt).valid
    assert res.ledger_path is not None and verify_file(res.ledger_path).valid


def test_v02_qldpc_end_to_end_live_lean_firewall_and_quarantine(
    lean_dir: Path,
    tmp_path: Path,
    qldpc_oracle: QLDPCHookOracle,
) -> None:
    """Run live Domain 4 (`qldpc_hooks`) end-to-end Arm F with Lean 4.12 + VacQ + Stim OOD."""
    kp = Ed25519KeyPair.generate(seed="pytest-qldpc-v02", key_id="pytest-qldpc-key")
    cfg = CompilerConfig(
        arm=CompilerArm.ARM_F,
        lean_dir=lean_dir,
        work_dir=tmp_path / "qldpc_arm_f",
        verify_lean=True,
        run_vacq=True,
        run_prospective=True,
        run_sequential_synthesis=True,
        max_ood_specs=8,
        key_pair=kp,
    )
    res = SeamForgeCompiler(cfg).run_arm(qldpc_oracle)
    assert len(res.synthesized_obstructions) >= 1
    fw = res.synthesized_obstructions[0]["firewall"]
    assert fw["passed"] and fw["lean_compiled"] and fw["axioms_clean"] and fw["vacq_rejected"]
    assert fw["l_tech"] == 1.0 and fw["l_cred"] == 1.0
    assert res.ood_false_pass_rate == 0.0
    assert res.ood_feasible_recall == 1.0
    assert res.sequential_success_rate == 1.0
    assert res.prospective_validations[-1]["passed"]
    assert verify_file(res.prospective_validations[-1]["manifest_path"]).valid
    assert res.ledger_path is not None and verify_file(res.ledger_path).valid

    # Coarse-round (R=1) poisoning quarantine check: Arm F quarantines 8/8 (0 poisoned lemmas)
    faulty = CoarseMeshFaultInjector(qldpc_oracle, fault_mode="coarse_mesh")
    res_f = SeamForgeCompiler(
        CompilerConfig(
            arm=CompilerArm.ARM_F,
            work_dir=tmp_path / "qldpc_poison_f",
            verify_lean=False,
            run_prospective=False,
            run_sequential_synthesis=False,
            max_ood_specs=2,
        )
    ).run_arm(qldpc_oracle, fault_injected_train_oracle=faulty)
    assert res_f.quarantined_count == len(qldpc_oracle.train_catalog())
    assert len(res_f.synthesized_obstructions) == 0


def test_salvage_ledger_monotonic_non_harm_and_quarantine_isolation(
    tmp_path: Path,
    photonics_oracle: NonlinearPhotonicsOracle,
) -> None:
    """Verify append-only hash chain, strict quarantine isolation, consolidation yield,
    and Monotonic Non-Harm Gate rejecting harmful rules while accepting non-harmful ones."""
    ledger_path = tmp_path / "salvage_ledger.jsonl"
    ledger = SalvageLedger(ledger_path)

    ledger.record_clean_design(
        "nonlinear_photonics", "clean_1", {"N_pairs": 4}, {"Pi_photonics": 0.08, "Pi_bd": 0.02}, 0.95, 0.25
    )
    ledger.record_clean_design(
        "nonlinear_photonics", "clean_2", {"N_pairs": 4}, {"Pi_photonics": 0.14, "Pi_bd": 0.05}, 0.89, 0.19
    )
    ledger.record_failed_physics(
        "nonlinear_photonics", "fail_1", {"N_pairs": 5}, {"Pi_photonics": 0.85, "Pi_bd": 0.10}, 0.42, -0.28
    )
    ledger.record_failed_physics(
        "nonlinear_photonics", "fail_2", {"N_pairs": 5}, {"Pi_photonics": 1.60, "Pi_bd": 0.15}, 0.21, -0.49
    )
    ledger.record_quarantined_coarse_mesh(
        "nonlinear_photonics", "bad_mesh_1", {"N_pairs": 4}, 0.42, 0.05, "coarse_mesh_artifact"
    )
    ledger.record_quarantined_coarse_mesh(
        "nonlinear_photonics", "bad_mesh_2", {"N_pairs": 4}, 0.38, 0.09, "unconverged_newton"
    )

    assert ledger.verify_hash_chain()
    assert len(ledger.quarantined_alerts("nonlinear_photonics")) == 2
    assert len(ledger.qualified_failures("nonlinear_photonics")) == 2

    harmful = ledger.check_monotonic_non_harm(
        "nonlinear_photonics",
        safe_predicate=lambda _p, pi: pi["Pi_photonics"] <= 0.10,
    )
    assert not harmful.passed
    assert harmful.regressed_design_ids == ["clean_2"]
    assert harmful.regression_rate == 0.5

    safe_nh = ledger.check_monotonic_non_harm(
        "nonlinear_photonics",
        safe_predicate=lambda _p, pi: pi["Pi_photonics"] <= 0.35,
    )
    assert safe_nh.passed and safe_nh.regression_rate == 0.0

    cons = ledger.consolidate_and_salvage("nonlinear_photonics", min_coverage=1)
    assert cons.scanned_failures == 2 and cons.quarantined_skipped == 2
    assert len(cons.salvaged_lemmas) >= 1
    assert cons.metrics.salvage_yield == 1.0
    assert cons.metrics.non_harm_regression_rate == 0.0
    assert cons.metrics.chain_integrity_valid

    reloaded = SalvageLedger(ledger_path)
    assert len(reloaded.records) == len(ledger.records) and reloaded.verify_hash_chain()
    reloaded.seal()
    assert verify_file(ledger_path).valid

    faulty = CoarseMeshFaultInjector(photonics_oracle, fault_mode="coarse_mesh")
    res_f = SeamForgeCompiler(
        CompilerConfig(
            arm=CompilerArm.ARM_F,
            work_dir=tmp_path / "poison_f",
            verify_lean=False,
            run_prospective=False,
            run_sequential_synthesis=False,
            max_ood_specs=2,
        )
    ).run_arm(photonics_oracle, fault_injected_train_oracle=faulty)
    assert res_f.quarantined_count == len(photonics_oracle.train_catalog())
    assert len(res_f.synthesized_obstructions) == 0

    res_e2 = SeamForgeCompiler(
        CompilerConfig(
            arm=CompilerArm.ARM_E_NO_QUAL,
            work_dir=tmp_path / "poison_e2",
            verify_lean=False,
            run_prospective=False,
            run_sequential_synthesis=False,
            max_ood_specs=2,
        )
    ).run_arm(photonics_oracle, fault_injected_train_oracle=faulty)
    assert res_e2.quarantined_count == 0
    assert len(res_e2.synthesized_obstructions) >= 1


def test_rfc8032_ed25519_rfc6962_merkle_and_tamper_rejection(tmp_path: Path) -> None:
    """Verify official RFC 8032 Section 7.1 Ed25519 test vectors, RFC 6962 Merkle proofs,
    and deterministic rejection of any 1-bit tamper in payload, signature, key, leaf, or CLI."""
    sk1 = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
    pk1_expected = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
    sig1_expected = bytes.fromhex(
        "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
        "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
    )
    assert ed25519_public_key(sk1) == pk1_expected
    assert ed25519_sign(sk1, b"") == sig1_expected
    assert ed25519_verify(pk1_expected, b"", sig1_expected)

    sk2 = bytes.fromhex("4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb")
    pk2_expected = bytes.fromhex("3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c")
    sig2_expected = bytes.fromhex(
        "92a009a9f0d4cab8720e820b5f642540a2b27b5416503f8fb3762223ebdb69da"
        "085ac1e43e15996e458f3613d0f11d8c387b2eaeb4302aeeb00d291612bb0c00"
    )
    assert ed25519_public_key(sk2) == pk2_expected
    assert ed25519_sign(sk2, b"\x72") == sig2_expected
    assert ed25519_verify(pk2_expected, b"\x72", sig2_expected)
    assert not ed25519_verify(pk2_expected, b"\x73", sig2_expected)

    leaves = [f"leaf-{i}".encode("utf-8") for i in range(5)]
    root = compute_merkle_root(leaves)
    for idx in range(len(leaves)):
        proof = compute_merkle_proof(leaves, idx)
        assert verify_merkle_proof(leaves[idx], idx, len(leaves), proof, root)
        assert not verify_merkle_proof(leaves[idx] + b"X", idx, len(leaves), proof, root)
        bad_proof = copy.deepcopy(proof)
        bad_proof[0]["hash_hex"] = ("ff" if not bad_proof[0]["hash_hex"].startswith("ff") else "00") + bad_proof[0]["hash_hex"][2:]
        assert not verify_merkle_proof(leaves[idx], idx, len(leaves), bad_proof, root)

    kp = Ed25519KeyPair.generate(seed="pytest-tamper-check", key_id="pytest-signer")
    payload = {"domain": "solid_mechanics", "ood_false_pass_rate": 0.0, "recall": 1.0}
    doc = seal_document(payload, key_pair=kp, artifact_type="arena_test")
    assert verify_document(doc, expected_public_key_hex=kp.public_hex).valid

    t_payload = copy.deepcopy(doc)
    t_payload["payload"]["recall"] = 0.99
    assert not verify_document(t_payload).valid

    t_sig = copy.deepcopy(doc)
    sig_ba = bytearray(bytes.fromhex(t_sig["receipt"]["signature_hex"]))
    sig_ba[0] ^= 0x01
    t_sig["receipt"]["signature_hex"] = sig_ba.hex()
    assert not verify_document(t_sig).valid

    other_kp = Ed25519KeyPair.generate(seed="other-key")
    assert not verify_document(doc, expected_public_key_hex=other_kp.public_hex).valid

    t_root = copy.deepcopy(doc)
    t_root["receipt"]["merkle_root_hex"] = "0" * 64
    assert not verify_document(t_root).valid

    good_file = tmp_path / "good_receipt.json"
    seal_file(payload, good_file, key_pair=kp, artifact_type="cli_test")
    proc_ok = subprocess.run(
        [sys.executable, "-m", "seamforge.cli", "verify-receipts", str(good_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_ok.returncode == 0, proc_ok.stdout + proc_ok.stderr

    bad_file = tmp_path / "tampered_receipt.json"
    bad_file.write_text(
        good_file.read_text(encoding="utf-8").replace("solid_mechanics", "solid_mechanicX"),
        encoding="utf-8",
    )
    proc_bad = subprocess.run(
        [sys.executable, "-m", "seamforge.cli", "verify-receipts", str(bad_file)],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_bad.returncode == 1

"""SeamForge Command-Line Interface.

Subcommands:
  - `seamforge run`: Run the SeamForge closed-loop compiler (or any baseline Arm A-F)
    on one or all continuum physics domains and optionally emit a sealed Ed25519 receipt.
  - `seamforge verify-firewall`: Audit Lean 4 modules through the 5-layer Anti-Gaming
    Firewall, run the 24-attack mutation suite, and optionally run the Z3-unknown ablation.
  - `seamforge verify-receipts`: Deterministically verify Ed25519 + RFC 6962 Merkle
    receipts and append-only salvage ledgers offline.
  - `seamforge benchmark`: Execute an apples-to-apples multi-arm x multi-domain benchmark
    sweep and seal all results with Ed25519 + RFC 6962 Merkle roots.
  - `seamforge audit-lean`: Drop-in 5-layer Faithfulness & Anti-Gaming audit on ANY
    external `.lean` file or directory (`#print axioms`, junk linter, `VacQ`, frozen spec).
  - `seamforge audit-stim`: Drop-in Stim 1.16.0 determinism, biased-noise (`eta = p_Z/p_X`),
    Pauli-twirled coherent over-rotation (`p_Z = sin^2(theta/2)`), `Pi_hook_TO` witness,
    Lean 4 witness emission, and `R -> R + 2` round-invariance audit on ANY `.stim` circuit.
  - `seamforge wrap-ccx`: Drop-in ASME V&V 10 CalculiX/Abaqus `.inp` wrapper checking
    convergence, negative eigenvalues, cutbacks, peak observables, and `h -> h/2` mesh error.
  - `seamforge wrap-openfoam`: Drop-in ASME V&V 20 OpenFOAM case wrapper checking
    dictionaries, Courant `Co_max`, continuity errors, residual stalls, and Roache `GCI_fine`.
  - `seamforge audit-abaqus`: Drop-in ASME V&V 10 Abaqus/CalculiX `.sta`/`.msg`/`.dat`
    log auditor checking cutbacks (`U`), severe discontinuity iterations, negative eigenvalues,
    plastic-strain/contact non-convergence, and `h -> h/2` mesh-refinement delta.
  - `seamforge run-cfd`: Native multi-grid (`h, h/2, h/4`) 2D incompressible laminar CFD
    runner (real OpenFOAM `icoFoam` when on PATH, or built-in 2nd-order MAC projection
    FVM reference solver) wired directly into `wrap-openfoam` ASME V&V 20 Roache GCI
    qualification and Ed25519 receipt sealing.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict
import json
from pathlib import Path
from typing import Any, Sequence

from seamforge.physics import ORACLE_REGISTRY, get_oracle
from seamforge.receipts.merkle_ed25519 import Ed25519KeyPair, seal_file, verify_file
from seamforge.solvers.openfoam_native import (
    BACKEND_BUILTIN_FVM,
    BACKEND_NATIVE_OPENFOAM,
    SUPPORTED_CASES,
    format_run_cfd_report,
    run_multigrid_cfd,
)
from seamforge.synthesis.compiler import (
    CompilerArm,
    CompilerConfig,
    SeamForgeCompiler,
    run_benchmark_matrix,
)
from seamforge.synthesis.obstruction_synth import DEFAULT_LEAN_DIR
from seamforge.tools import (
    audit_abaqus,
    audit_lean,
    audit_stim,
    format_audit_abaqus_report,
    format_audit_lean_report,
    format_audit_stim_report,
    format_wrap_ccx_report,
    format_wrap_openfoam_report,
    wrap_ccx,
    wrap_openfoam,
)

_ARM_CHOICES = [a.value for a in CompilerArm]
_DOMAIN_CHOICES = list(ORACLE_REGISTRY.keys()) + ["all"]


def _resolve_domains(domain_args: list[str]) -> list[str]:
    if not domain_args or "all" in domain_args:
        return ["solid_mechanics", "nonlinear_photonics", "thermo_fluids", "qldpc_hooks"]
    out: list[str] = []
    for d in domain_args:
        if d not in ORACLE_REGISTRY:
            raise ValueError(f"Unknown domain {d!r}; valid: {sorted(ORACLE_REGISTRY)}")
        if d not in out:
            out.append(d)
    return out


def _cmd_run(args: argparse.Namespace) -> int:
    domains = _resolve_domains([args.domain])
    arm = CompilerArm(args.arm)
    kp = Ed25519KeyPair.generate(seed=args.seed, key_id=f"seamforge-cli-{arm.value}")
    lean_dir = Path(args.lean_dir).resolve()

    outputs: dict[str, Any] = {}
    for dom in domains:
        oracle = get_oracle(dom)
        work_dir = Path(args.work_dir) / dom if args.work_dir else None
        cfg = CompilerConfig(
            arm=arm,
            lean_dir=lean_dir,
            work_dir=work_dir,
            verify_lean=not args.no_lean,
            run_vacq=not args.no_vacq,
            run_prospective=not args.no_prospective,
            run_sequential_synthesis=not args.no_seq,
            max_ood_specs=args.max_ood,
            key_pair=kp,
            seed=args.seed,
        )
        compiler = SeamForgeCompiler(cfg)
        res = compiler.run_arm(oracle)
        outputs[dom] = res.to_dict()
        print(
            f"[{dom}] {arm.label}\n"
            f"  OOD False-Pass Rate : {res.ood_false_pass_rate * 100:5.1f}% "
            f"({res.arm_false_passes}/{res.arm_accepted} accepted)\n"
            f"  OOD Feasible Recall : {res.ood_feasible_recall * 100:5.1f}% "
            f"({res.arm_true_safe_accepted}/{res.ood_true_safe} safe)\n"
            f"  Solver Calls        : total={res.total_solver_calls} "
            f"(train={res.train_solver_calls}, prosp={res.prospective_solver_calls}, seq={res.sequential_solver_calls})\n"
            f"  Promoted Lemmas     : {len(res.synthesized_obstructions)} | "
            f"Quarantined={res.quarantined_count} | Wall={res.wall_s:.2f}s"
        )

    if args.output:
        sealed = seal_file(
            {"schema": "seamforge.cli_run.v1", "arm": arm.value, "domains": outputs},
            args.output,
            key_pair=kp,
            artifact_type="seamforge_cli_run",
        )
        rcpt = sealed["receipt"]
        print(
            f"Sealed receipt written to {args.output}\n"
            f"  Merkle Root : {rcpt['merkle_root_hex']}\n"
            f"  Payload SHA : {rcpt['payload_sha256']}\n"
            f"  Public Key  : {rcpt['public_key_hex']}"
        )
    return 0


def _cmd_verify_firewall(args: argparse.Namespace) -> int:
    lean_dir = Path(args.lean_dir).resolve()
    run_lean = not args.no_lean
    report_payload: dict[str, Any] = {"lean_dir": str(lean_dir), "run_lean": run_lean}
    all_ok = True

    if args.run_mutations or not args.run_z3_ablation:
        from seamforge.firewall.mutation_suite import run_mutation_suite

        mut_rep = run_mutation_suite(lean_dir, run_lean=run_lean)
        report_payload["mutation_suite"] = asdict(mut_rep)
        all_ok = all_ok and mut_rep.all_passed
        print(
            f"Firewall 24-Attack Mutation Suite: "
            f"caught={mut_rep.attacks_caught}/{mut_rep.total_attacks} ({mut_rep.catch_rate * 100:.1f}%) | "
            f"genuine_passed={mut_rep.genuine_passed}/{mut_rep.total_genuine} "
            f"(FP={mut_rep.false_positive_rate * 100:.1f}%) | "
            f"elapsed={mut_rep.total_elapsed_s:.2f}s"
        )

    if args.run_z3_ablation:
        from seamforge.firewall.z3_unknown_ablation import run_z3_unknown_ablation

        z3_rep = run_z3_unknown_ablation(lean_dir, run_lean=run_lean)
        z3_dict = asdict(z3_rep) if hasattr(z3_rep, "__dataclass_fields__") else z3_rep
        report_payload["z3_unknown_ablation"] = z3_dict
        print("Z3-unknown vs Lean 4 Kernel Ablation completed.")

    if args.output:
        kp = Ed25519KeyPair.generate(seed=args.seed, key_id="seamforge-firewall-audit")
        sealed = seal_file(
            report_payload,
            args.output,
            key_pair=kp,
            artifact_type="seamforge_firewall_report",
        )
        print(
            f"Sealed firewall report written to {args.output} "
            f"(merkle={sealed['receipt']['merkle_root_hex'][:16]}...)"
        )

    return 0 if all_ok else 1


def _cmd_verify_receipts(args: argparse.Namespace) -> int:
    all_valid = True
    for raw_path in args.paths:
        p = Path(raw_path)
        rep = verify_file(p, expected_public_key_hex=args.public_key)
        status = "VALID" if rep.valid else "INVALID"
        print(
            f"[{status}] {p}\n"
            f"  artifact_type : {rep.artifact_type}\n"
            f"  key_id        : {rep.key_id}\n"
            f"  merkle_root   : {rep.merkle_root_hex}\n"
            f"  payload_sha256: {rep.payload_sha256}\n"
            f"  leaf_count    : {rep.leaf_count}"
        )
        if not rep.valid:
            all_valid = False
            for err in rep.errors:
                print(f"  ERROR: {err}")
    return 0 if all_valid else 1


def _cmd_benchmark(args: argparse.Namespace) -> int:
    domains = _resolve_domains(args.domains)
    arms = [CompilerArm(a) for a in args.arms]
    oracles = {d: get_oracle(d) for d in domains}
    out_dir = Path(args.output_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    kp = Ed25519KeyPair.generate(seed=args.seed, key_id="seamforge-benchmark-cli")

    sealed = run_benchmark_matrix(
        oracles,
        arms=arms,
        lean_dir=Path(args.lean_dir).resolve(),
        output_dir=out_dir,
        verify_lean=not args.no_lean,
        run_vacq=not args.no_vacq,
        run_prospective=not args.no_prospective,
        run_sequential_synthesis=not args.no_seq,
        max_ood_specs=args.max_ood,
        key_pair=kp,
        seed=args.seed,
    )

    out_json = out_dir / "benchmark_matrix_sealed.json"
    out_json.write_text(
        json.dumps(sealed, indent=2, sort_keys=True, ensure_ascii=True) + "\n",
        encoding="utf-8",
    )

    print("\n=== SeamForge Benchmark Matrix Summary ===")
    for dom, dom_arms in sealed["payload"]["results"].items():
        print(f"\nDomain: {dom}")
        print(f"  {'Arm':<24s} {'FP Rate':>9s} {'Recall':>8s} {'Calls':>7s} {'SeqSucc':>8s}")
        for a_key, r in dom_arms.items():
            print(
                f"  {a_key:<24s} {r['ood_false_pass_rate']*100:8.1f}% "
                f"{r['ood_feasible_recall']*100:7.1f}% {r['total_solver_calls']:7d} "
                f"{r['sequential_success_rate']*100:7.1f}%"
            )

    rcpt = sealed["receipt"]
    print(
        f"\nSealed benchmark written to {out_json}\n"
        f"  Merkle Root : {rcpt['merkle_root_hex']}\n"
        f"  Payload SHA : {rcpt['payload_sha256']}\n"
        f"  Public Key  : {rcpt['public_key_hex']}"
    )
    return 0


def _cmd_audit_lean(args: argparse.Namespace) -> int:
    report = audit_lean(
        args.path,
        frozen_spec_path=args.frozen_spec,
        lean_dir=args.lean_dir,
        skip_vacq=args.skip_vacq,
        seal_path=args.seal,
        timeout_s=args.timeout,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_audit_lean_report(report))
    return int(report["exit_code"])


def _cmd_audit_stim(args: argparse.Namespace) -> int:
    noise_model = args.noise_model
    if noise_model == "native":
        if args.bias_eta is not None and args.coherent_theta is not None:
            raise ValueError(
                "Specify --noise-model biased or --noise-model coherent-twirl when both "
                "--bias-eta and --coherent-theta are provided."
            )
        if args.bias_eta is not None:
            noise_model = "biased"
        elif args.coherent_theta is not None:
            noise_model = "coherent-twirl"

    report = audit_stim(
        args.circuit,
        code_distance=args.code_distance,
        fine_circuit_path=args.fine_circuit,
        max_search_errors=args.max_search_errors,
        noise_model=noise_model,
        physical_error_rate=args.physical_error_rate,
        bias_eta=100.0 if args.bias_eta is None else float(args.bias_eta),
        coherent_theta=0.04 if args.coherent_theta is None else float(args.coherent_theta),
        emit_lean_path=args.emit_lean,
        seal_path=args.seal,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_audit_stim_report(report))
    return int(report["exit_code"])


def _cmd_wrap_ccx(args: argparse.Namespace) -> int:
    report = wrap_ccx(
        args.deck,
        fine_deck_path=args.fine_deck,
        ccx_bin=args.ccx_bin,
        mesh_tol=args.mesh_tol,
        seal_path=args.seal,
        timeout_s=args.timeout,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_wrap_ccx_report(report))
    return int(report["exit_code"])


def _cmd_wrap_openfoam(args: argparse.Namespace) -> int:
    report = wrap_openfoam(
        args.case_dir,
        fine_case_dir=args.fine_case,
        medium_case_dir=args.medium_case,
        log_file=args.log_file,
        refinement_ratio=args.refinement_ratio,
        order_p=args.order_p,
        gci_tol=args.gci_tol,
        max_courant=args.max_courant,
        max_continuity=args.max_continuity,
        residual_tol=args.residual_tol,
        seal_path=args.seal,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_wrap_openfoam_report(report))
    return int(report["exit_code"])


def _cmd_audit_abaqus(args: argparse.Namespace) -> int:
    report = audit_abaqus(
        args.path,
        fine_path=args.fine_path,
        mesh_tol=args.mesh_tol,
        max_cutbacks=args.max_cutbacks,
        max_sdi=args.max_sdi,
        include_siblings=not args.no_siblings,
        seal_path=args.seal,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_audit_abaqus_report(report))
    return int(report["exit_code"])


def _cmd_run_cfd(args: argparse.Namespace) -> int:
    try:
        grids = [int(tok.strip()) for tok in str(args.grids).split(",") if tok.strip()]
    except ValueError as exc:
        raise ValueError(
            f"Invalid --grids value {args.grids!r}; expected 3 comma-separated integers like 16,32,64"
        ) from exc

    report = run_multigrid_cfd(
        case_type=args.case,
        reynolds=args.reynolds,
        grids=grids,
        dt=args.dt,
        end_time=args.end_time,
        gci_tol=args.gci_tol,
        max_courant=args.max_courant,
        max_continuity=args.max_continuity,
        residual_tol=args.residual_tol,
        output_dir=args.output_dir,
        backend=args.backend,
        seal_path=args.seal,
        seed=args.seed,
    )
    if args.json:
        print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True))
    else:
        print(format_run_cfd_report(report))
    return int(report["exit_code"])


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="seamforge",
        description="SeamForge: Formal-to-Continuum Counterexample-Guided Scientific Compiler",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    # seamforge run
    p_run = sub.add_parser("run", help="Run SeamForge compiler or baseline arm on a continuum domain")
    p_run.add_argument("--domain", default="all", choices=_DOMAIN_CHOICES)
    p_run.add_argument("--arm", default="F", choices=_ARM_CHOICES)
    p_run.add_argument("--lean-dir", default=str(DEFAULT_LEAN_DIR))
    p_run.add_argument("--work-dir", default=None)
    p_run.add_argument("--output", default=None, help="Path to write Ed25519-sealed JSON receipt")
    p_run.add_argument("--max-ood", type=int, default=None, help="Limit number of OOD specs evaluated")
    p_run.add_argument("--no-lean", action="store_true", help="Skip live Lean 4 compilation (Z3 only)")
    p_run.add_argument("--no-vacq", action="store_true", help="Skip opaque VacQ Lean probe")
    p_run.add_argument("--no-prospective", action="store_true", help="Skip prospective straddling validation")
    p_run.add_argument("--no-seq", action="store_true", help="Skip sequential multi-target design synthesis")
    p_run.add_argument("--seed", default="seamforge-cli-v1")
    p_run.set_defaults(func=_cmd_run)

    # seamforge verify-firewall
    p_fw = sub.add_parser("verify-firewall", help="Run 5-layer Firewall 24-attack mutation & Lean audits")
    p_fw.add_argument("--lean-dir", default=str(DEFAULT_LEAN_DIR))
    p_fw.add_argument("--run-mutations", action="store_true", help="Run 24-attack gaming mutation suite")
    p_fw.add_argument("--run-z3-ablation", action="store_true", help="Run Z3-unknown vs Lean 4 ablation")
    p_fw.add_argument("--no-lean", action="store_true", help="Run static/Z3 layers without invoking Lean")
    p_fw.add_argument("--output", default=None, help="Path to write Ed25519-sealed audit report")
    p_fw.add_argument("--seed", default="seamforge-firewall-v1")
    p_fw.set_defaults(func=_cmd_verify_firewall)

    # seamforge verify-receipts
    p_vr = sub.add_parser("verify-receipts", help="Offline verify Ed25519 + RFC 6962 Merkle receipts")
    p_vr.add_argument("paths", nargs="+", help="Receipt JSON or salvage_ledger.jsonl file path(s)")
    p_vr.add_argument("--public-key", default=None, help="Optional pinned 64-hex Ed25519 public key")
    p_vr.set_defaults(func=_cmd_verify_receipts)

    # seamforge benchmark
    p_bm = sub.add_parser("benchmark", help="Run multi-arm x multi-domain benchmark sweep")
    p_bm.add_argument("--domains", nargs="+", default=["all"], choices=_DOMAIN_CHOICES)
    p_bm.add_argument("--arms", nargs="+", default=["A", "B", "C", "D", "E_no_salvage", "F"], choices=_ARM_CHOICES)
    p_bm.add_argument("--lean-dir", default=str(DEFAULT_LEAN_DIR))
    p_bm.add_argument("--output-dir", default="benchmarks/results")
    p_bm.add_argument("--max-ood", type=int, default=None)
    p_bm.add_argument("--no-lean", action="store_true")
    p_bm.add_argument("--no-vacq", action="store_true")
    p_bm.add_argument("--no-prospective", action="store_true")
    p_bm.add_argument("--no-seq", action="store_true")
    p_bm.add_argument("--seed", default="seamforge-benchmark-v1")
    p_bm.set_defaults(func=_cmd_benchmark)

    # seamforge audit-lean <path>
    p_al = sub.add_parser(
        "audit-lean",
        help="Audit any external .lean file or directory through the 5-layer Anti-Gaming Firewall",
    )
    p_al.add_argument("path", help="Path to a .lean file or directory of .lean files")
    p_al.add_argument(
        "--frozen-spec",
        default=None,
        help="Optional reference .lean file (or directory) to enforce frozen theorem signatures",
    )
    p_al.add_argument(
        "--lean-dir",
        default=None,
        help="Optional Lake/Lean project root (auto-detected if omitted)",
    )
    p_al.add_argument(
        "--skip-vacq",
        action="store_true",
        help="Skip live opaque VacQ non-vacuity checks",
    )
    p_al.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle audit receipt",
    )
    p_al.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_al.add_argument("--timeout", type=float, default=180.0, help="Per-file Lean timeout in seconds")
    p_al.add_argument("--seed", default="seamforge-audit-lean-v1", help="Ed25519 key seed when sealing")
    p_al.set_defaults(func=_cmd_audit_lean)

    # seamforge audit-stim <circuit.stim>
    p_as = sub.add_parser(
        "audit-stim",
        help="Audit any external .stim QEC circuit for determinism, biased/coherent noise, Pi_hook_TO, and round invariance",
    )
    p_as.add_argument("circuit", help="Path to a .stim circuit file")
    p_as.add_argument(
        "--code-distance",
        type=int,
        default=None,
        help="Expected static code distance d_code; exits 1 if d_circ < d_code (hook collapse)",
    )
    p_as.add_argument(
        "--fine-circuit",
        default=None,
        help="Optional R+2 round-depth .stim circuit to verify d_circ invariance (Tier C vs D)",
    )
    p_as.add_argument(
        "--max-search-errors",
        type=int,
        default=4,
        help="Maximum detection-event set / edge degree for undetectable logical error search (default: 4)",
    )
    p_as.add_argument(
        "--noise-model",
        default="native",
        choices=("native", "uniform", "si1000", "biased", "coherent-twirl"),
        help="Circuit-level noise model to audit or inject (default: native)",
    )
    p_as.add_argument(
        "-p",
        "--physical-error-rate",
        type=float,
        default=0.001,
        help="Base physical error rate p for injected noise models (default: 0.001)",
    )
    p_as.add_argument(
        "--bias-eta",
        type=float,
        default=None,
        help="Z-bias ratio eta = p_Z / p_X for --noise-model biased (default: 100.0)",
    )
    p_as.add_argument(
        "--coherent-theta",
        type=float,
        default=None,
        help="Coherent Z over-rotation angle theta in radians for --noise-model coherent-twirl (default: 0.04)",
    )
    p_as.add_argument(
        "--emit-lean",
        default=None,
        help="Optional output path to write the generated Lean 4 theorem witness snippet",
    )
    p_as.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle audit receipt",
    )
    p_as.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_as.add_argument("--seed", default="seamforge-audit-stim-v1", help="Ed25519 key seed when sealing")
    p_as.set_defaults(func=_cmd_audit_stim)

    # seamforge wrap-ccx <deck.inp>
    p_wc = sub.add_parser(
        "wrap-ccx",
        help="Run and ASME V&V 10 qualify any external CalculiX/Abaqus .inp deck",
    )
    p_wc.add_argument("deck", help="Path to a CalculiX/Abaqus .inp input deck")
    p_wc.add_argument(
        "--fine-deck",
        default=None,
        help="Optional h/2 refined .inp deck for ASME V&V 10 Tier-C mesh convergence gating",
    )
    p_wc.add_argument(
        "--ccx-bin",
        default=None,
        help="Optional explicit path to CalculiX ccx binary (auto-detects local pixi or PATH)",
    )
    p_wc.add_argument(
        "--mesh-tol",
        type=float,
        default=0.05,
        help="Maximum allowed h -> h/2 relative error across peak observables (default: 0.05)",
    )
    p_wc.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle evidence receipt",
    )
    p_wc.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_wc.add_argument("--timeout", type=float, default=180.0, help="Per-deck CalculiX timeout in seconds")
    p_wc.add_argument("--seed", default="seamforge-wrap-ccx-v1", help="Ed25519 key seed when sealing")
    p_wc.set_defaults(func=_cmd_wrap_ccx)

    # seamforge wrap-openfoam <case_dir> [--fine-case <dir>]
    p_of = sub.add_parser(
        "wrap-openfoam",
        help="Audit and ASME V&V 20 Roache GCI qualify any external OpenFOAM case directory",
    )
    p_of.add_argument("case_dir", help="Path to an OpenFOAM case directory")
    p_of.add_argument(
        "--fine-case",
        default=None,
        help="Optional refined-mesh OpenFOAM case directory for ASME V&V 20 Roache GCI_fine gating",
    )
    p_of.add_argument(
        "--medium-case",
        default=None,
        help="Optional intermediate-mesh OpenFOAM case directory for 3-grid Roache GCI and monotonicity",
    )
    p_of.add_argument(
        "--log-file",
        default=None,
        help="Optional explicit solver log path inside the coarse case directory",
    )
    p_of.add_argument(
        "--refinement-ratio",
        type=float,
        default=None,
        help="Grid refinement ratio r = h_coarse / h_fine (auto-detected from cell counts or default 2.0)",
    )
    p_of.add_argument(
        "--order-p",
        type=float,
        default=2.0,
        help="Formal spatial discretization order p for 2-grid Roache GCI (default: 2.0)",
    )
    p_of.add_argument(
        "--gci-tol",
        type=float,
        default=0.05,
        help="Maximum allowed Roache GCI_fine for ASME V&V 20 Tier-C qualification (default: 0.05)",
    )
    p_of.add_argument(
        "--max-courant",
        type=float,
        default=1.0,
        help="Maximum allowed peak Courant number Co_max before Tier-D quarantine (default: 1.0)",
    )
    p_of.add_argument(
        "--max-continuity",
        type=float,
        default=1e-3,
        help="Maximum allowed global/cumulative continuity error before quarantine (default: 1e-3)",
    )
    p_of.add_argument(
        "--residual-tol",
        type=float,
        default=1e-4,
        help="Maximum allowed final solver residual before stall/non-convergence quarantine (default: 1e-4)",
    )
    p_of.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle ASME V&V 20 receipt",
    )
    p_of.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_of.add_argument("--seed", default="seamforge-wrap-openfoam-v1", help="Ed25519 key seed when sealing")
    p_of.set_defaults(func=_cmd_wrap_openfoam)

    # seamforge audit-abaqus <sta_or_dat_path> [--fine-path <path>]
    p_abq = sub.add_parser(
        "audit-abaqus",
        help="Audit real Abaqus/CalculiX .sta/.msg/.dat solver logs for ASME V&V 10 qualification",
    )
    p_abq.add_argument("path", help="Path to an Abaqus/CalculiX .sta, .msg, or .dat solver log")
    p_abq.add_argument(
        "--fine-path",
        default=None,
        help="Optional h/2 refined-mesh .sta/.msg/.dat log for ASME V&V 10 Tier-C delta gating",
    )
    p_abq.add_argument(
        "--mesh-tol",
        type=float,
        default=0.05,
        help="Maximum allowed h -> h/2 relative delta across shared observables (default: 0.05)",
    )
    p_abq.add_argument(
        "--max-cutbacks",
        type=int,
        default=0,
        help="Maximum allowed unconverged increment cutbacks (U) before quarantine (default: 0)",
    )
    p_abq.add_argument(
        "--max-sdi",
        type=int,
        default=8,
        help="Maximum allowed Severe Discontinuity Iterations per increment before quarantine (default: 8)",
    )
    p_abq.add_argument(
        "--no-siblings",
        action="store_true",
        help="Inspect only the explicitly passed file without auto-loading sibling .sta/.msg/.dat logs",
    )
    p_abq.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle ASME V&V 10 receipt",
    )
    p_abq.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_abq.add_argument("--seed", default="seamforge-audit-abaqus-v1", help="Ed25519 key seed when sealing")
    p_abq.set_defaults(func=_cmd_audit_abaqus)

    # seamforge run-cfd [--case cavity|poiseuille] [--grids 16,32,64]
    p_cfd = sub.add_parser(
        "run-cfd",
        help="Run a 3-grid (h, h/2, h/4) 2D laminar CFD benchmark and qualify via wrap-openfoam (ASME V&V 20)",
    )
    p_cfd.add_argument(
        "--case",
        default="cavity",
        choices=SUPPORTED_CASES,
        help="2D laminar CFD benchmark case (default: cavity)",
    )
    p_cfd.add_argument(
        "--reynolds",
        type=float,
        default=100.0,
        help="Reynolds number Re = U_ref * L_ref / nu (default: 100.0)",
    )
    p_cfd.add_argument(
        "--grids",
        default="16,32,64",
        help="Comma-separated 3-grid hierarchy coarse,medium,fine (default: 16,32,64)",
    )
    p_cfd.add_argument(
        "--dt",
        type=float,
        default=None,
        help="Optional explicit time step dt applied to all grids (omit for CFL-safe auto dt)",
    )
    p_cfd.add_argument(
        "--end-time",
        type=float,
        default=None,
        help="Simulation end time (default: 12.0 for cavity, 10.0 for poiseuille)",
    )
    p_cfd.add_argument(
        "--gci-tol",
        type=float,
        default=0.03,
        help="Maximum allowed 3-grid Roache GCI_fine for Tier-C qualification (default: 0.03)",
    )
    p_cfd.add_argument(
        "--max-courant",
        type=float,
        default=1.0,
        help="Maximum allowed peak Courant number Co_max before Tier-D quarantine (default: 1.0)",
    )
    p_cfd.add_argument(
        "--max-continuity",
        type=float,
        default=1e-3,
        help="Maximum allowed continuity error before quarantine (default: 1e-3)",
    )
    p_cfd.add_argument(
        "--residual-tol",
        type=float,
        default=1e-4,
        help="Maximum allowed final solver residual before quarantine (default: 1e-4)",
    )
    p_cfd.add_argument(
        "--output-dir",
        default=None,
        help="Optional directory to keep the generated 3-grid OpenFOAM case trees",
    )
    p_cfd.add_argument(
        "--backend",
        default="auto",
        choices=("auto", BACKEND_NATIVE_OPENFOAM, BACKEND_BUILTIN_FVM),
        help="Solver backend: auto (native icoFoam if on PATH else built_in_fvm_reference)",
    )
    p_cfd.add_argument(
        "--seal",
        default=None,
        help="Optional output path to write an Ed25519 + RFC 6962 Merkle ASME V&V 20 receipt",
    )
    p_cfd.add_argument("--json", action="store_true", help="Emit structured JSON report to stdout")
    p_cfd.add_argument("--seed", default="seamforge-run-cfd-v05", help="Ed25519 key seed when sealing")
    p_cfd.set_defaults(func=_cmd_run_cfd)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    return int(args.func(args))


if __name__ == "__main__":
    raise SystemExit(main())

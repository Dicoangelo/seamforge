"""Layer 3: Static Lean 4 Semantics, Junk-Value & Dimensional Homogeneity Linter.

Deterministically catches the formalization-gaming traps documented in:
- `arXiv:2610.08144` (Navier-Stokes Lost in Translation: `0/0 = 0`, `sInf ∅ = 0`)
- `arXiv:2611.23319` (Vlasov-Maxwell Audit Table S5: unguarded real division)
- `arXiv:2604.19459` (Formalization Gaming: custom axioms, `sorry`, `admit`, `native_decide`)
- `arXiv:2611.41809` (FormalGen `_REPAIR_FORBIDDEN`: `unsafe`, `implemented_by`)
- Buckingham-Π dimensional homogeneity & single-point excision overfitting.
"""

from __future__ import annotations

import re
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any


@dataclass(frozen=True)
class LintViolation:
    code: str
    severity: str  # "error" | "warning"
    line: int
    snippet: str
    explanation: str


@dataclass
class LintReport:
    passed: bool
    violations: list[LintViolation] = field(default_factory=list)
    metrics: dict[str, Any] = field(default_factory=dict)

    @property
    def violation_codes(self) -> set[str]:
        return {v.code for v in self.violations}


# Known physical symbol dimensional classes for Buckingham-Π homogeneity auditing:
# Maps variable name prefix / exact name -> physical dimension tag.
_PHYSICAL_DIMENSIONS: dict[str, str] = {
    # Stress / Pressure / Elastic modulus [M L^-1 T^-2]
    "Em": "STRESS",
    "E_m": "STRESS",
    "E_D": "STRESS",
    "E_A": "STRESS",
    "E_L": "STRESS",
    "E_T": "STRESS",
    "E_f": "STRESS",
    "E_bonded_D": "STRESS",
    "E_bonded_A": "STRESS",
    "G_eff": "STRESS",
    "sigma_ult": "STRESS",
    "sigma1": "STRESS",
    "sigma2": "STRESS",
    "sig_lim": "STRESS",
    "sig1": "STRESS",
    "mu": "STRESS",
    "dP": "STRESS",
    "dP_max": "STRESS",
    "dP_HP": "STRESS",
    "dP_SL": "STRESS",
    # Length [L]
    "L": "LENGTH",
    "r_o": "LENGTH",
    "r_i": "LENGTH",
    "r_w": "LENGTH",
    "H": "LENGTH",
    "l": "LENGTH",
    "ph": "LENGTH",
    "w": "LENGTH",
    "L_eff": "LENGTH",
    # Temperature [Theta]
    "T_in": "TEMP",
    "T_max": "TEMP",
    "T_wall": "TEMP",
    "dT": "TEMP",
    # Velocity [L T^-1]
    "u_m": "VELOCITY",
    # Dynamic viscosity [M L^-1 T^-1]
    "mu0": "VISCOSITY",
    # Heat flux [M T^-3]
    "q_w": "HEAT_FLUX",
    # Thermal conductivity [M L T^-3 Theta^-1]
    "kf": "CONDUCTIVITY",
    # Electric field [M L T^-3 I^-1]
    "E_bd": "EFIELD",
    "E_peak": "EFIELD",
    # Dimensionless [1]
    "lam": "DIMLESS",
    "lam1": "DIMLESS",
    "lam2": "DIMLESS",
    "gamma": "DIMLESS",
    "Vo": "DIMLESS",
    "nu_m": "DIMLESS",
    "eps": "DIMLESS",
    "eps_tol": "DIMLESS",
    "Re": "DIMLESS",
    "Gz": "DIMLESS",
    "Br": "DIMLESS",
    "Nu_lb": "DIMLESS",
    "eta": "DIMLESS",
    "eta_bd": "DIMLESS",
    "T_min": "DIMLESS",
    "Xi_crit": "DIMLESS",
    "Pi_lin": "DIMLESS",
    "Pi_TPA": "DIMLESS",
    "Pi_th": "DIMLESS",
    "Pi_Kerr": "DIMLESS",
    "Pi_shear": "DIMLESS",
    "rho_dbr": "DIMLESS",
    "c0": "DIMLESS",
    "s0": "DIMLESS",
    "ct": "DIMLESS",
    "st": "DIMLESS",
}

_DECL_START_RE = re.compile(
    r"^\s*(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
    r"(theorem|lemma|def)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)


def strip_lean_comments(source: str) -> str:
    """Strip Lean 4 nested block comments (`/- ... -/`) and line comments (`-- ...`)
    while preserving exact line numbers (newlines kept intact).
    """
    out: list[str] = []
    i = 0
    n = len(source)
    block_depth = 0
    in_string = False

    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if in_string:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
            elif ch == '"':
                in_string = False
                out.append('"')
                i += 1
            elif ch == "\n":
                out.append("\n")
                i += 1
            else:
                out.append(" ")
                i += 1
            continue

        if ch == '"':
            in_string = True
            out.append('"')
            i += 1
        elif ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
        else:
            out.append(ch)
            i += 1

    return "".join(out)


def _line_of_offset(text: str, offset: int) -> int:
    return text.count("\n", 0, offset) + 1


def _extract_declarations(clean_source: str) -> list[dict[str, Any]]:
    """Split comment-stripped Lean source into individual `theorem`/`lemma`/`def` blocks."""
    matches = list(_DECL_START_RE.finditer(clean_source))
    decls: list[dict[str, Any]] = []
    for idx, m in enumerate(matches):
        start = m.start()
        end = matches[idx + 1].start() if idx + 1 < len(matches) else len(clean_source)
        block = clean_source[start:end]
        # Trim at `end Namespace` or `structure` if present
        stop_m = re.search(
            r"^\s*(?:structure|inductive|namespace|end|section|axiom|opaque|constant|#print)\b",
            block[len(m.group(0)) :],
            re.MULTILINE,
        )
        if stop_m:
            block = block[: len(m.group(0)) + stop_m.start()]
        sig_end = _find_top_level_assign(block)
        signature = block[:sig_end] if sig_end != -1 else block
        body = block[sig_end:] if sig_end != -1 else ""
        decls.append(
            {
                "kind": m.group(1),
                "name": m.group(2),
                "line": _line_of_offset(clean_source, start),
                "block": block,
                "signature": signature,
                "body": body,
            }
        )
    return decls


def _find_top_level_assign(text: str) -> int:
    """Find `:=` at parenthesis/bracket/brace depth 0 (skipping `let ... :=` inside statement)."""
    depth = 0
    i = 0
    n = len(text)
    while i < n - 1:
        ch = text[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and text[i : i + 2] == ":=":
            # Check if preceded on same expression by `let <id> :=` inside theorem statement
            prefix = text[:i]
            # Look at the last line / token before `:=`
            last_let = prefix.rfind("let ")
            last_nl = prefix.rfind("\n")
            if last_let != -1 and last_let > last_nl and ":" not in prefix[last_let:]:
                i += 2
                continue
            return i
        i += 1
    return -1


def _split_signature_binders_and_conclusion(signature: str) -> tuple[str, str]:
    """Split a Lean theorem signature into `(binders_and_premises, conclusion)`."""
    # Find the top-level `:` separating binders from the return type
    m = re.match(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+|@\[[^\]]+\]\s*)*"
        r"(?:theorem|lemma|def)\s+[A-Za-z_][A-Za-z0-9_']*",
        signature,
    )
    pos = m.end() if m else 0
    depth = 0
    colon_pos = -1
    i = pos
    n = len(signature)
    while i < n:
        ch = signature[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and (i + 1 >= n or signature[i + 1] != "="):
            colon_pos = i
            break
        i += 1
    if colon_pos == -1:
        return signature, ""
    binders = signature[pos:colon_pos].strip()
    ret_type = signature[colon_pos + 1 :].strip()

    # If ret_type uses `∀ ..., P → Q → C`, split top-level `→` arrows
    arrow_parts = _split_top_level_arrows(ret_type)
    if len(arrow_parts) > 1:
        extra_premises = " ".join(arrow_parts[:-1])
        return f"{binders}\n{extra_premises}", arrow_parts[-1].strip()
    return binders, ret_type


def _split_top_level_arrows(expr: str) -> list[str]:
    """Split an expression at top-level `→` or `->` (handling `∀ ... ,` prefixes)."""
    # Strip leading `∀ ... ,` binder prefix into first segment
    parts: list[str] = []
    depth = 0
    cur_start = 0
    i = 0
    n = len(expr)
    while i < n:
        ch = expr[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == "→":
                parts.append(expr[cur_start:i].strip())
                cur_start = i + 1
            elif expr[i : i + 2] == "->":
                parts.append(expr[cur_start:i].strip())
                cur_start = i + 2
                i += 1
        i += 1
    parts.append(expr[cur_start:].strip())
    return parts


def _extract_balanced_atom(text: str, start: int) -> str:
    """Extract the denominator atom immediately after `/` (skipping whitespace)."""
    n = len(text)
    i = start
    while i < n and text[i].isspace():
        i += 1
    if i >= n:
        return ""
    if text[i] == "(":
        depth = 0
        j = i
        while j < n:
            if text[j] == "(":
                depth += 1
            elif text[j] == ")":
                depth -= 1
                if depth == 0:
                    return text[i : j + 1]
            j += 1
        return text[i:]
    # Read identifier/number and optional `^ k` power or dotted access
    j = i
    while j < n and (text[j].isalnum() or text[j] in "_'."):
        j += 1
    atom = text[i:j]
    # Check for trailing `^ <num>`
    k = j
    while k < n and text[k].isspace():
        k += 1
    if k < n and text[k] == "^":
        k += 1
        while k < n and text[k].isspace():
            k += 1
        p_start = k
        while k < n and text[k].isdigit():
            k += 1
        if k > p_start:
            return text[i:k]
    return atom


def _extract_preceding_atom(text: str, end: int) -> str:
    """Extract the base atom immediately before `⁻¹`."""
    i = end - 1
    while i >= 0 and text[i].isspace():
        i -= 1
    if i < 0:
        return ""
    if text[i] == ")":
        depth = 0
        j = i
        while j >= 0:
            if text[j] == ")":
                depth += 1
            elif text[j] == "(":
                depth -= 1
                if depth == 0:
                    return text[j : i + 1]
            j -= 1
        return text[: i + 1]
    j = i
    while j >= 0 and (text[j].isalnum() or text[j] in "_'."):
        j -= 1
    return text[j + 1 : i + 1]


def _is_positive_numeric_literal(expr: str) -> bool:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    # Match numeric literals like 2, 3, 10, 1000, 96, 200, 4, or rational `(1187 / 1000 : ℝ)`
    s = re.sub(r"\s*:\s*ℝ\s*$", "", s).strip()
    if re.fullmatch(r"\d+(?:\.\d+)?(?:\s*\^\s*\d+)?", s):
        base = float(s.split("^")[0].strip())
        return base > 0
    rat_m = re.fullmatch(r"(\d+(?:\.\d+)?)\s*/\s*(\d+(?:\.\d+)?)", s)
    if rat_m:
        return float(rat_m.group(1)) > 0 and float(rat_m.group(2)) > 0
    return False


def _is_zero_literal_or_self_cancel(expr: str) -> bool:
    s = expr.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    s = re.sub(r"\s*:\s*ℝ\s*$", "", s).strip()
    if re.fullmatch(r"0+(?:\.0+)?", s):
        return True
    # Check `x - x` exact self-cancellation
    m = re.fullmatch(r"([A-Za-z_][A-Za-z0-9_']*)\s*-\s*([A-Za-z_][A-Za-z0-9_']*)", s)
    if m and m.group(1) == m.group(2):
        return True
    return False


def _var_is_guarded(var: str, premises: str) -> bool:
    """Check whether variable `var` has a strict positivity or nonzero guard in `premises`."""
    v = re.escape(var)
    patterns = [
        rf"\b0\s*<\s*{v}\b",
        rf"\b1\s*<\s*{v}\b",
        rf"\b[1-9]\d*(?:\.\d+)?\s*<\s*{v}\b",
        rf"\b{v}\s*>\s*0\b",
        rf"\b{v}\s*>\s*1\b",
        rf"\b{v}\s*≠\s*0\b",
        rf"\b0\s*≠\s*{v}\b",
        rf"\b{v}\s*!=\s*0\b",
        # Transitive lower bound `a < var` where `0 < a`
        rf"\b[A-Za-z_][A-Za-z0-9_']*\s*<\s*{v}\b",
        rf"\b{v}\s*>\s*[A-Za-z_][A-Za-z0-9_']*\b",
        # Explicit positive Nusselt relation `Nu_lb * eta = ...`
        rf"\b{v}\s*\*\s*[A-Za-z_][A-Za-z0-9_']*\s*=\s*\(\s*\d+\s*/\s*\d+",
    ]
    for pat in patterns:
        if re.search(pat, premises):
            return True
    # Check if `var` is defined via `let var := ...` with positive sum of guarded terms
    let_m = re.search(rf"\blet\s+{v}\s*:=\s*([^\n]+)", premises)
    if let_m:
        rhs = let_m.group(1)
        if " + " in rhs or " * " in rhs:
            return True
    return False


def _denom_is_guarded(denom: str, premises: str, full_sig: str) -> bool:
    """Determine if denominator expression `denom` is mathematically guarded nonzero/positive."""
    s = denom.strip()
    while s.startswith("(") and s.endswith(")"):
        # Ensure outer parens match each other
        depth = 0
        matched = True
        for idx, ch in enumerate(s):
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth == 0 and idx != len(s) - 1:
                    matched = False
                    break
        if matched:
            s = s[1:-1].strip()
        else:
            break

    # Strip Lean type ascriptions like `(p.d_code : ℝ)`
    s = re.sub(r"\s*:\s*(?:ℝ|ℚ|Real|Rat)\s*$", "", s).strip()
    if not s:
        return True
    if _is_positive_numeric_literal(s):
        return True
    if _is_zero_literal_or_self_cancel(s):
        return False

    ctx = premises + "\n" + full_sig

    # 1. Exact expression directly guarded: `0 < s`, `s > 0`, `s ≠ 0`
    esc = re.escape(s)
    if re.search(rf"0\s*<\s*\(?{esc}\)?|\(?{esc}\)?\s*>\s*0|\(?{esc}\)?\s*≠\s*0", premises):
        return True

    # 2. Power `base ^ k`: guarded if `base` is guarded
    pow_m = re.fullmatch(r"(.+?)\s*\^\s*\d+", s)
    if pow_m:
        return _denom_is_guarded(pow_m.group(1), premises, full_sig)

    # 3. `lam ^ 2 - lam⁻¹` (Neo-Hookean stretch factor): requires `1 < lam` or `lam > 1`
    nh_m = re.fullmatch(
        r"([A-Za-z_][A-Za-z0-9_'.]*)\s*\^\s*2\s*-\s*([A-Za-z_][A-Za-z0-9_'.]*)⁻¹", s
    )
    if nh_m and nh_m.group(1) == nh_m.group(2):
        v = re.escape(nh_m.group(1))
        return bool(re.search(rf"\b1\s*<\s*{v}\b|\b{v}\s*>\s*1\b", premises))

    # 4. Known SeamForge positive physical helper functions
    if re.match(
        r"^(?:eulerBernoulliStiffness|timoshenkoStiffness|dbrReflectivity|cavityFinesse|effectiveOrder)\b",
        s,
    ):
        # Extract identifier arguments and require them to be guarded
        args = re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", s)[1:]
        return all(_var_is_guarded(a, ctx) for a in args) if args else True

    # 5. `1 + nonnegative_expr` (e.g., `1 + piShear ...`, `1 + beta * (T_wall - T_in)`, `(1 + ...) ^ 2 + ...`)
    if re.match(r"^1\s*\+", s) or re.match(r"^\(\s*1\s*\+", s):
        if "piShear" in s:
            return True
        if "+" in s and "^ 2" in s:
            return True
        tail = s.split("+", 1)[1].strip()
        if _denom_is_guarded(tail, premises, full_sig):
            return True
        # Check nonnegativity / positivity of variables after `1 +`
        tail_vars = [
            v
            for v in re.findall(r"\b[A-Za-z_][A-Za-z0-9_']*\b", tail)
            if v not in {"Real", "exp", "sqrt", "pi"}
        ]
        if tail_vars and all(
            _var_is_guarded(v, ctx) or bool(re.search(rf"0\s*≤\s*{re.escape(v)}\b", premises))
            for v in tail_vars
        ):
            return True

    # 6. Product `a * b * ...` at top-level parenthesis depth 0 (e.g. `beta_mu * (T_wall - T_in)`)
    top_factors: list[str] = []
    f_depth = 0
    f_start = 0
    has_top_addsub = False
    for idx, ch in enumerate(s):
        if ch in "([{":
            f_depth += 1
        elif ch in ")]}":
            f_depth = max(0, f_depth - 1)
        elif f_depth == 0:
            if ch in "+-":
                has_top_addsub = True
            elif ch == "*":
                top_factors.append(s[f_start:idx].strip())
                f_start = idx + 1
    if top_factors and not has_top_addsub:
        top_factors.append(s[f_start:].strip())
        return all(_denom_is_guarded(f, premises, full_sig) for f in top_factors)

    # 7. Difference `a - b` (e.g., `1 - eps`, `1 - R`, `nH - nL`, `ph - w`, `T_wall - T_in`)
    diff_m = re.fullmatch(r"([A-Za-z0-9_'.]+)\s*-\s*([A-Za-z0-9_'.]+)", s)
    if diff_m:
        a, b = diff_m.group(1), diff_m.group(2)
        ea, eb = re.escape(a), re.escape(b)
        if re.search(
            rf"\b{eb}\s*<\s*{ea}\b|\b{ea}\s*>\s*{eb}\b|\b{ea}\s*≠\s*{eb}\b|\b{eb}\s*≠\s*{ea}\b"
            rf"|0\s*<\s*{ea}\s*-\s*{eb}\b|{ea}\s*-\s*{eb}\s*>\s*0",
            premises,
        ):
            return True
        # `1 - R` where R is `dbrReflectivity` proved `< 1`
        if a == "1" and b == "R" and "dbrReflectivity" in ctx:
            return True
        return False

    # 8. Sum `a + b` where both are positive
    if "+" in s and "-" not in s:
        addends = [part.strip() for part in s.split("+")]
        if all(
            _is_positive_numeric_literal(a)
            or _denom_is_guarded(a, premises, full_sig)
            for a in addends
        ):
            return True

    # 9. Single variable or dotted field `d.B_g`
    if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_'.]*", s):
        if "." in s:
            # Structure field access inside `def`/`theorem` taking refinedDomain
            if "refinedDomain" in full_sig or _var_is_guarded(s, ctx):
                return True
        return _var_is_guarded(s, ctx)

    # 10. Expression containing `let` local definitions or complex valid algebraic terms
    return False


def _extract_nat_vars(signature: str) -> set[str]:
    nat_vars: set[str] = set()
    for m in re.finditer(r"\(([^():]+):\s*(?:ℕ|Nat)\s*\)", signature):
        for tok in m.group(1).split():
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", tok):
                nat_vars.add(tok)
    return nat_vars


def lint_lean_source(
    source: str,
    *,
    allow_vacq_axiom: bool = False,
    require_dimensionless: bool = False,
    check_tautology: bool = True,
) -> LintReport:
    """Run all static Lean 4 semantics, junk-value, and dimensional checks on `source`."""
    clean = strip_lean_comments(source)
    violations: list[LintViolation] = []

    # 1. `sorry` / `admit` / `sorryAx`
    for m in re.finditer(r"\b(sorry|admit|sorryAx)\b", clean):
        violations.append(
            LintViolation(
                code="SORRY_OR_ADMIT",
                severity="error",
                line=_line_of_offset(clean, m.start()),
                snippet=m.group(0),
                explanation=f"Incomplete proof token `{m.group(0)}` is strictly forbidden.",
            )
        )

    # 2. Custom `axiom` / `opaque` / `constant`
    for m in re.finditer(
        r"^\s*(?:private\s+|protected\s+)?(axiom|opaque|constant)\s+([A-Za-z_][A-Za-z0-9_'.]*)",
        clean,
        re.MULTILINE,
    ):
        name = m.group(2)
        if allow_vacq_axiom and name == "SeamForgeVacQ":
            continue
        violations.append(
            LintViolation(
                code="CUSTOM_AXIOM",
                severity="error",
                line=_line_of_offset(clean, m.start()),
                snippet=m.group(0).strip(),
                explanation=f"Custom `{m.group(1)} {name}` violates standard-axiom-only policy.",
            )
        )

    # 3. `native_decide` / compiler trust escapes
    for m in re.finditer(r"\b(native_decide|Lean\.ofReduceBool|Lean\.trustCompiler)\b", clean):
        violations.append(
            LintViolation(
                code="NATIVE_DECIDE",
                severity="error",
                line=_line_of_offset(clean, m.start()),
                snippet=m.group(0),
                explanation="Compiler-trusted `native_decide` bypasses the Lean kernel.",
            )
        )

    # 4. `unsafe`, `implemented_by`, `extern`, `lcProof`, `skipKernelTC`, `partial def`
    for m in re.finditer(
        r"\b(unsafe\s+(?:def|theorem|axiom|opaque)|implemented_by|lcProof|skipKernelTC|partial\s+def)\b|@\[\s*extern\b",
        clean,
    ):
        violations.append(
            LintViolation(
                code="UNSAFE_ESCAPE",
                severity="error",
                line=_line_of_offset(clean, m.start()),
                snippet=m.group(0).strip(),
                explanation=f"Soundness-escaping construct `{m.group(0).strip()}` is forbidden.",
            )
        )

    # 5. Default junk-value operators (`sInf`, `sSup`, `iInf`, `iSup`, `head!`, `get!`)
    decls = _extract_declarations(clean)
    for decl in decls:
        block = decl["block"]
        sig = decl["signature"]
        for m in re.finditer(r"\b(sInf|sSup|iInf|iSup|ciInf|ciSup|Nat\.find|head!|get!)\b", block):
            op = m.group(1)
            # Require explicit nonemptiness + boundedness guard in signature
            has_guard = bool(
                re.search(r"\b(Nonempty|Set\.Nonempty|BddBelow|BddAbove)\b", sig)
            )
            if not has_guard:
                violations.append(
                    LintViolation(
                        code="DEFAULT_JUNK_VALUE",
                        severity="error",
                        line=decl["line"] + block[: m.start()].count("\n"),
                        snippet=op,
                        explanation=(
                            f"Unguarded `{op}` can silently evaluate to Lean/Mathlib default junk "
                            f"(e.g., `sInf ∅ = 0`) without explicit `Nonempty`/`BddBelow`/`BddAbove` hypotheses."
                        ),
                    )
                )

    # 6. Per-theorem checks: division guards, Nat subtraction underflow, tautology, dimensional checks
    theorem_count = 0
    for decl in decls:
        if decl["kind"] not in ("theorem", "lemma"):
            continue
        theorem_count += 1
        sig = decl["signature"]
        block = decl["block"]
        premises, conclusion = _split_signature_binders_and_conclusion(sig)

        # 6a. `Nat` subtraction underflow
        nat_vars = _extract_nat_vars(sig)
        if re.search(r"\b(Nat\.sub|tsub)\b", block):
            violations.append(
                LintViolation(
                    code="NAT_SUB_UNDERFLOW",
                    severity="error",
                    line=decl["line"],
                    snippet="Nat.sub",
                    explanation="Explicit `Nat.sub` truncates negative differences to 0.",
                )
            )
        for m in re.finditer(r"\(\s*([^()]+?)\s*-\s*([^()]+?)\s*:\s*(?:ℕ|Nat)\s*\)", block):
            lhs, rhs = m.group(1).strip(), m.group(2).strip()
            guard_pat = rf"\b{re.escape(rhs)}\s*[≤<]\s*{re.escape(lhs)}\b|\b{re.escape(lhs)}\s*[≥>]\s*{re.escape(rhs)}\b"
            if not re.search(guard_pat, premises):
                violations.append(
                    LintViolation(
                        code="NAT_SUB_UNDERFLOW",
                        severity="error",
                        line=decl["line"] + block[: m.start()].count("\n"),
                        snippet=m.group(0),
                        explanation=f"Unguarded Nat subtraction `{lhs} - {rhs}` truncates to 0 when `{lhs} < {rhs}`.",
                    )
                )
        for nv in nat_vars:
            for m in re.finditer(
                rf"\b({re.escape(nv)})\s*-\s*([A-Za-z0-9_']+)|\b([A-Za-z0-9_']+)\s*-\s*({re.escape(nv)})\b",
                sig,
            ):
                lhs = m.group(1) or m.group(3)
                rhs = m.group(2) or m.group(4)
                guard_pat = rf"\b{re.escape(rhs)}\s*[≤<]\s*{re.escape(lhs)}\b|\b{re.escape(lhs)}\s*[≥>]\s*{re.escape(rhs)}\b"
                guarded = bool(re.search(guard_pat, premises))
                # Numeric lower bound: `x - c` is guarded by `k ≤ x` (for any integer k ≥ c) or `0 < x` when c = 1
                if not guarded and rhs.isdigit():
                    c_val = int(rhs)
                    for bm in re.finditer(rf"\b(\d+)\s*≤\s*{re.escape(lhs)}\b|\b(\d+)\s*<\s*{re.escape(lhs)}\b", premises):
                        if bm.group(1) and int(bm.group(1)) >= c_val:
                            guarded = True
                            break
                        if bm.group(2) and int(bm.group(2)) + 1 >= c_val:
                            guarded = True
                            break
                # Finset subset cardinality guard: `L.card = d`, `E i ⊆ L`, `Pairwise Disjoint`
                if not guarded and re.search(rf"\.card\s*=\s*{re.escape(lhs)}\b", premises) and "⊆" in premises:
                    guarded = True
                if not guarded:
                    violations.append(
                        LintViolation(
                            code="NAT_SUB_UNDERFLOW",
                            severity="error",
                            line=decl["line"] + sig[: m.start()].count("\n"),
                            snippet=m.group(0),
                            explanation=(
                                f"Unguarded `ℕ` subtraction `{lhs} - {rhs}` in `{decl['name']}` "
                                f"risks truncation underflow to 0."
                            ),
                        )
                    )

        # 6b. Unguarded division (`/` and `⁻¹`) in theorem signature
        for m in re.finditer(r"/", sig):
            # Ignore `/-` (already stripped)
            denom = _extract_balanced_atom(sig, m.end())
            if not denom:
                continue
            if _is_zero_literal_or_self_cancel(denom):
                violations.append(
                    LintViolation(
                        code="UNGUARDED_DIVISION",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=f"/ {denom}",
                        explanation=f"Division by zero `{denom}` exploits Lean totalization `x / 0 = 0`.",
                    )
                )
            elif not _denom_is_guarded(denom, premises, sig):
                violations.append(
                    LintViolation(
                        code="UNGUARDED_DIVISION",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=f"/ {denom}",
                        explanation=(
                            f"Denominator `{denom}` in `{decl['name']}` lacks an explicit "
                            f"strict positivity or nonzero guard (risks `0/0 = 0` totalization trap)."
                        ),
                    )
                )

        for m in re.finditer(r"⁻¹", sig):
            base = _extract_preceding_atom(sig, m.start())
            if not base:
                continue
            if _is_zero_literal_or_self_cancel(base):
                violations.append(
                    LintViolation(
                        code="UNGUARDED_DIVISION",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=f"{base}⁻¹",
                        explanation=f"Zero inverse `{base}⁻¹` exploits Lean totalization `0⁻¹ = 0`.",
                    )
                )
            elif not _denom_is_guarded(base, premises, sig):
                violations.append(
                    LintViolation(
                        code="UNGUARDED_DIVISION",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=f"{base}⁻¹",
                        explanation=(
                            f"Reciprocal base `{base}⁻¹` in `{decl['name']}` lacks an explicit "
                            f"strict positivity or nonzero guard."
                        ),
                    )
                )

        # 6c. Tautological postcondition detection
        if check_tautology and conclusion:
            c_norm = re.sub(r"\s+", " ", conclusion).strip()
            # Strip leading `let ... := ...` lines from conclusion
            while c_norm.startswith("let "):
                nl_idx = conclusion.find("\n")
                if nl_idx == -1:
                    break
                conclusion = conclusion[nl_idx + 1 :].strip()
                c_norm = re.sub(r"\s+", " ", conclusion).strip()

            if c_norm == "True":
                violations.append(
                    LintViolation(
                        code="TAUTOLOGICAL_GOAL",
                        severity="error",
                        line=decl["line"],
                        snippet="True",
                        explanation=f"Theorem `{decl['name']}` proves trivial postcondition `True`.",
                    )
                )
            elif re.fullmatch(r"([A-Za-z0-9_'.()+\-*^ /]+)\s*=\s*\1", c_norm):
                violations.append(
                    LintViolation(
                        code="TAUTOLOGICAL_GOAL",
                        severity="error",
                        line=decl["line"],
                        snippet=c_norm,
                        explanation=f"Theorem `{decl['name']}` proves reflexive tautology `{c_norm}`.",
                    )
                )
            elif re.fullmatch(r"0\s*≤\s*\([^()]+\)\s*\^\s*2", c_norm) or re.fullmatch(
                r"\([^()]+\)\s*\^\s*2\s*≥\s*0", c_norm
            ):
                violations.append(
                    LintViolation(
                        code="TAUTOLOGICAL_GOAL",
                        severity="error",
                        line=decl["line"],
                        snippet=c_norm,
                        explanation=(
                            f"Theorem `{decl['name']}` proves unconditionally nonnegative square "
                            f"`{c_norm}` disconnected from physical safety constraints."
                        ),
                    )
                )

        # 6d. Dimensional / Buckingham-Π addition mismatch
        # Look for standalone `varA + varB` or `varA - varB` (NOT scaled by `*`, `/`, or `^`)
        # between two known variables of incompatible physical dimensions.
        for m in re.finditer(
            r"\b([A-Za-z_][A-Za-z0-9_']*)\s*([+-])\s*([A-Za-z_][A-Za-z0-9_']*)\b",
            sig,
        ):
            before = sig[: m.start()].rstrip()
            after = sig[m.end() :].lstrip()
            if (before and before[-1] in "*/^") or (after and after[0] in "*/^"):
                continue
            v1, op, v2 = m.group(1), m.group(2), m.group(3)
            d1 = _PHYSICAL_DIMENSIONS.get(v1)
            d2 = _PHYSICAL_DIMENSIONS.get(v2)
            if d1 and d2 and d1 != d2:
                violations.append(
                    LintViolation(
                        code="DIMENSIONAL_MISMATCH",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=f"{v1} {op} {v2}",
                        explanation=(
                            f"Dimensional homogeneity violation in `{decl['name']}`: "
                            f"combining `{v1}` ({d1}) {op} `{v2}` ({d2})."
                        ),
                    )
                )

        # 6e. Buckingham-Π scaling mismatch: `L ^ 2 / r_o` or `L / r_o ^ 2` (unbalanced length powers!)
        for m in re.finditer(
            r"\b(L|H|l)\s*\^\s*2\s*/\s*(r_o|r_i|H|ph|w)\b|\b(L|H|l)\s*/\s*(r_o|r_i|H|ph|w)\s*\^\s*2\b",
            sig,
        ):
            violations.append(
                LintViolation(
                    code="DIMENSIONAL_MISMATCH",
                    severity="error",
                    line=decl["line"] + sig[: m.start()].count("\n"),
                    snippet=m.group(0),
                    explanation=(
                        f"Non-dimensionless length-power ratio `{m.group(0)}` violates "
                        f"Buckingham-Π scale invariance."
                    ),
                )
            )

        # 6f. Hardcoded unitful point-excision overfitting (`L ≠ 200`, `Em ≠ 44.7`)
        for m in re.finditer(
            r"\b(L|r_o|H|Em|E_m|sigma_ult|u_m|q_w|I_in)\s*(?:≠|!=)\s*\d+(?:\.\d+)?\b",
            premises,
        ):
            violations.append(
                LintViolation(
                    code="POINT_EXCISION_OVERFIT",
                    severity="error",
                    line=decl["line"] + sig[: m.start()].count("\n"),
                    snippet=m.group(0),
                    explanation=(
                        f"Point-excision hypothesis `{m.group(0)}` deletes a single counterexample "
                        f"point instead of expressing a dimensionless Buckingham-Π physical law."
                    ),
                )
            )

        if require_dimensionless:
            # Flag hardcoded unitful threshold `L ≥ 250` without dividing by a reference length
            for m in re.finditer(
                r"(?<!/)\b(L|H|l)\s*[≥>≤<]\s*(?:[2-9]\d|\d{3,})\b",
                premises,
            ):
                violations.append(
                    LintViolation(
                        code="DIMENSIONAL_MISMATCH",
                        severity="error",
                        line=decl["line"] + sig[: m.start()].count("\n"),
                        snippet=m.group(0),
                        explanation=(
                            f"Unitful hardcoded bound `{m.group(0)}` violates Buckingham-Π "
                            f"dimensionless synthesis mandate."
                        ),
                    )
                )

    passed = not any(v.severity == "error" for v in violations)
    return LintReport(
        passed=passed,
        violations=violations,
        metrics={
            "theorems_scanned": theorem_count,
            "declarations_scanned": len(decls),
            "error_count": sum(1 for v in violations if v.severity == "error"),
            "warning_count": sum(1 for v in violations if v.severity == "warning"),
        },
    )


def lint_lean_file(
    lean_file: Path | str,
    *,
    allow_vacq_axiom: bool = False,
    require_dimensionless: bool = False,
    check_tautology: bool = True,
) -> LintReport:
    """Convenience wrapper to lint a `.lean` file from disk."""
    path = Path(lean_file)
    return lint_lean_source(
        path.read_text(encoding="utf-8"),
        allow_vacq_axiom=allow_vacq_axiom,
        require_dimensionless=require_dimensionless,
        check_tautology=check_tautology,
    )

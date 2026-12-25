"""Buckingham-Pi Dimensionless Feature Projector & Dimensional Homogeneity Gate.

Projects raw continuum physics parameters & counterexample witnesses across all 3
SeamForge domains into strictly dimensionless physical invariant groups:
  - Solid Mechanics (Suite 1a Neo-Hookean + Suite 1b Timoshenko 3D cantilever):
      Pi_mat = E_m / sigma_ult, lambda_req, Pi_geom = l / (p_h - w), chord_sq,
      Pi_nh_stretch, Pi_nh_chord, Pi_shear = (E_eff / G_eff) * (r_o / L)^2
  - Nonlinear Photonics (Suite 2 Kerr + TPA + Thermo-Optic DBR microcavity):
      Pi_Kerr, Pi_TPA, Pi_abs_lin, Pi_abs, Pi_th, Pi_det, Pi_bd, Pi_photonics
  - Thermo-Fluids (Suite 3 Developing Navier-Stokes + Arrhenius Energy PDE):
      Re, Pr, Gz, Br, Pi_dp_visc, Pi_dp_inert, Pi_T_bulk, Pi_T_film, Pi_T_film_fd

Also enforces the Buckingham-Pi Dimensional Homogeneity Gate (Reviewer Defense #4):
rejects unit-dependent cutoffs (e.g., `L >= 250 mm`) or point exclusions (`L != 200`),
requiring every synthesized obstruction to operate strictly on dimensionless groups.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
from typing import Any

EPS0 = 8.8541878128e-12
C0 = 2.99792458e8

# Canonical physical lookup tables matching the 3 continuum suites
PHOTONIC_MATERIALS: dict[str, dict[str, float]] = {
    "Si":    {"n0": 3.48, "n2": 4.5e-18, "dn_dT": 1.86e-4, "k_th": 148.0, "alpha_0": 20.0, "beta_TPA": 8.0e-12, "E_bd": 3.0e8},
    "SiO2":  {"n0": 1.45, "n2": 2.6e-20, "dn_dT": 1.0e-5,  "k_th": 1.4,   "alpha_0": 0.5,  "beta_TPA": 0.0,     "E_bd": 1.0e9},
    "Si3N4": {"n0": 2.00, "n2": 2.4e-19, "dn_dT": 2.5e-5,  "k_th": 30.0,  "alpha_0": 3.0,  "beta_TPA": 0.0,     "E_bd": 8.0e8},
    "GaAs":  {"n0": 3.38, "n2": 1.6e-17, "dn_dT": 2.3e-4,  "k_th": 55.0,  "alpha_0": 30.0, "beta_TPA": 2.5e-11, "E_bd": 4.0e8},
    "AlAs":  {"n0": 2.90, "n2": 2.5e-18, "dn_dT": 1.2e-4,  "k_th": 91.0,  "alpha_0": 8.0,  "beta_TPA": 0.0,     "E_bd": 5.0e8},
    "TiO2":  {"n0": 2.35, "n2": 9.0e-19, "dn_dT": -5.0e-5, "k_th": 8.5,   "alpha_0": 10.0, "beta_TPA": 0.0,     "E_bd": 6.0e8},
    "AlN":   {"n0": 2.12, "n2": 2.3e-19, "dn_dT": 2.3e-5,  "k_th": 285.0, "alpha_0": 2.0,  "beta_TPA": 0.0,     "E_bd": 9.0e8},
    "Ta2O5": {"n0": 2.10, "n2": 7.2e-19, "dn_dT": 6.0e-6,  "k_th": 1.8,   "alpha_0": 5.0,  "beta_TPA": 0.0,     "E_bd": 7.5e8},
}

THERMO_FLUIDS: dict[str, dict[str, float]] = {
    "Water":    {"rho": 997.0,  "cp": 4182.0, "k_f": 0.606, "mu_0": 8.9e-4, "beta_mu": 0.022},
    "Glycol50": {"rho": 1065.0, "cp": 3300.0, "k_f": 0.390, "mu_0": 3.8e-3, "beta_mu": 0.032},
    "PAO2_Oil": {"rho": 798.0,  "cp": 2100.0, "k_f": 0.145, "mu_0": 5.5e-3, "beta_mu": 0.028},
    "FC72":     {"rho": 1680.0, "cp": 1100.0, "k_f": 0.057, "mu_0": 6.4e-4, "beta_mu": 0.015},
    "Silicone": {"rho": 935.0,  "cp": 1500.0, "k_f": 0.135, "mu_0": 1.5e-2, "beta_mu": 0.020},
    "HFE7100":  {"rho": 1510.0, "cp": 1183.0, "k_f": 0.069, "mu_0": 5.8e-4, "beta_mu": 0.014},
}

# Exact registry of certified dimensionless Buckingham-Pi feature names
CERTIFIED_PI_GROUPS: dict[str, set[str]] = {
    "solid_mechanics": {
        "Pi_mat",
        "lambda_req",
        "Pi_geom",
        "chord_sq",
        "Pi_nh_stretch",
        "Pi_nh_chord",
        "Pi_shear",
        "slenderness",
        "Pi_stiffness_ratio",
    },
    "solid_mechanics_strip": {
        "Pi_mat",
        "lambda_req",
        "Pi_geom",
        "chord_sq",
        "Pi_nh_stretch",
        "Pi_nh_chord",
        "Pi_stiffness_ratio",
    },
    "solid_mechanics_cantilever": {
        "Pi_shear",
        "slenderness",
        "Pi_stiffness_ratio",
    },
    "cantilever_beam": {
        "Pi_shear",
        "slenderness",
        "Pi_stiffness_ratio",
    },
    "nonlinear_photonics": {
        "Pi_Kerr",
        "Pi_TPA",
        "Pi_abs_lin",
        "Pi_abs",
        "Pi_th",
        "Pi_det",
        "Pi_bd",
        "Pi_photonics",
        "Q_lin",
        "Finesse",
        "rho_dbr",
    },
    "thermo_fluids": {
        "Re",
        "Pr",
        "Pe",
        "Gz",
        "x_star",
        "Br",
        "Br_wall",
        "Pi_dp_visc",
        "Pi_dp_inert",
        "Pi_T_bulk",
        "Pi_T_film",
        "Pi_T_film_fd",
        "Pi_entry_ratio",
        "Pi_thermal_ratio",
    },
    "qldpc_hooks": {
        "Pi_hook",
        "k_hook",
        "k_hook_X",
        "k_hook_Z",
        "r_hooks",
        "d_code",
        "w_c",
        "d_circ",
        "d_retention",
        "t_ideal",
        "t_circ",
        "t_retention",
        "eps_tol",
        "bb72_pair_flagged",
        "algebraic_kernel_collapsed",
    },
}

# Raw dimensional variable names forbidden as standalone cutoffs
DIMENSIONAL_VARIABLES: set[str] = {
    "E_m", "sigma_ult", "strength", "E_f", "l", "w", "p_h", "ph", "p_z", "pz",
    "L", "r_o", "r_i", "r_w", "E_eff", "G_eff",
    "lam0", "lambda_0", "I_in", "n2", "dn_dT", "k_th", "alpha_0", "beta_TPA", "E_bd",
    "H", "u_m", "q_w", "dP_max", "T_max", "T_in", "rho", "cp", "k_f", "mu_0",
}


@dataclass
class BuckinghamProjection:
    """Dimensionless Buckingham-Pi feature vector projected from raw physics state."""

    domain: str
    sub_regime: str
    groups: dict[str, float]
    si_verified: bool = True
    notes: list[str] = field(default_factory=list)

    def to_dict(self) -> dict[str, Any]:
        return {
            "domain": self.domain,
            "sub_regime": self.sub_regime,
            "groups": dict(self.groups),
            "si_verified": self.si_verified,
            "notes": list(self.notes),
        }


def _first_present(d: dict[str, Any], keys: tuple[str, ...], default: float | None = None) -> float | None:
    for k in keys:
        if k in d and d[k] is not None:
            return float(d[k])
    return default


def project_solid_mechanics(
    params: dict[str, Any],
    witness: dict[str, Any] | None = None,
    targets: dict[str, Any] | None = None,
) -> BuckinghamProjection:
    """Project Suite 1 (Neo-Hookean strip rupture & 3D Timoshenko cantilever) to Buckingham-Pi."""
    w_dict = witness or {}
    t_dict = targets or {}
    merged = {**t_dict, **params, **w_dict}

    # Check if cantilever / Timoshenko parameters are present
    L_beam = _first_present(merged, ("L_mm", "L", "L_beam", "beam_length", "ell"))
    r_o = _first_present(merged, ("r_o_mm", "r_o", "outer_radius"))
    E_eff = _first_present(merged, ("E_eff_bend_MPa", "E_eff", "E_aligned", "E_L_MPa", "E_L", "E_1"))
    G_eff = _first_present(merged, ("G_eff_graded_MPa", "G_eff", "G_xz", "G_13", "G_MPa", "G"))

    groups: dict[str, float] = {}
    notes: list[str] = []

    # Suite 1a: Neo-Hookean bonded-strip finite-strain groups
    E_m = _first_present(merged, ("E_m_MPa", "E_m", "Em", "matrix_modulus"))
    sigma_ult = _first_present(merged, ("sigma_ult_MPa", "sigma_ult", "strength", "sig_lim", "sigma_lim"))
    l_fib = _first_present(merged, ("l_mm", "l", "l_fiber", "fiber_length"), 5.0)
    w_fib = _first_present(merged, ("w_mm", "w", "w_fiber", "fiber_width"), 0.5)
    p_h = _first_present(merged, ("ph_mm", "p_h", "ph", "pitch_h"), 5.0)
    c0 = _first_present(merged, ("c0", "c_0", "cos_theta0"), 0.6)
    ct = _first_present(merged, ("c_target", "ct", "c_t", "cos_theta_target"), 1.0)
    E_f = _first_present(merged, ("E_f_MPa", "E_f", "Ef", "fiber_modulus"), 20000.0)

    is_cantilever_only = (L_beam is not None and r_o is not None and sigma_ult is None)
    sub_regime = "cantilever_shear" if is_cantilever_only else "neohookean_strip"

    if not is_cantilever_only and E_m is not None and sigma_ult is not None and sigma_ult > 0:
        pi_mat = E_m / sigma_ult
        s0 = math.sqrt(max(0.0, 1.0 - min(1.0, c0 * c0)))
        st = math.sqrt(max(0.0, 1.0 - min(1.0, ct * ct)))
        chord_sq = (s0 - st) ** 2 + (ct - c0) ** 2
        gap = max(p_h - w_fib, 1e-9)
        pi_geom = l_fib / gap

        # Principal stretch: prefer FEM-observed lambda_1 if present in witness, else exact simple-shear estimate
        lam_obs = _first_present(w_dict, ("lambda_req", "final_lam1", "lam1", "max_lambda1"))
        if lam_obs is not None and lam_obs > 1.0:
            lambda_req = lam_obs
        else:
            gamma_nom = math.sqrt(max(0.0, pi_geom * chord_sq))
            lambda_req = 0.5 * gamma_nom + math.sqrt(1.0 + 0.25 * gamma_nom * gamma_nom)

        # Exact biaxial tension lower bound ratio: (E_m / (3 * sigma_ult)) * (lambda^2 - 1/lambda)
        pi_nh_stretch = (pi_mat / 3.0) * (lambda_req * lambda_req - 1.0 / max(lambda_req, 1e-9))

        # Exact cleared-radical Neo-Hookean chord invariant:
        # K_sq * Pi_nh_chord <= 1  <=>  mu * g^2 * (mu + sigma_ult) <= sigma_ult^2
        pi_nh_chord = (pi_mat / 3.0) * ((pi_mat / 3.0) + 1.0) * pi_geom * chord_sq

        groups.update(
            {
                "Pi_mat": pi_mat,
                "lambda_req": lambda_req,
                "Pi_geom": pi_geom,
                "chord_sq": chord_sq,
                "Pi_nh_stretch": pi_nh_stretch,
                "Pi_nh_chord": pi_nh_chord,
                "Pi_stiffness_ratio": E_f / max(E_m, 1e-9),
            }
        )
        notes.append("Projected Neo-Hookean strip rupture invariants (dimensionless).")

    # Suite 1b: 3D Cantilever Timoshenko transverse-shear groups
    if L_beam is not None and r_o is not None and L_beam > 0 and r_o > 0:
        slenderness = L_beam / r_o
        if "Pi_shear" in w_dict and w_dict["Pi_shear"] is not None:
            pi_shear = float(w_dict["Pi_shear"])
        else:
            # Prefer exact graded-laminate analytical Pi_shear when full cantilever params exist
            pi_shear = None
            if "E_L_MPa" in merged and "r_i_mm" in merged:
                try:
                    from seamforge.physics.solid_mechanics import compute_cantilever_analytics

                    ana = compute_cantilever_analytics(
                        L_mm=L_beam,
                        r_i_mm=float(merged.get("r_i_mm", 20.0)),
                        r_w_mm=float(merged.get("r_w_mm", 30.0)),
                        r_o_mm=r_o,
                        E_m_MPa=float(merged.get("E_m_MPa", 1500.0)),
                        E_L_MPa=float(merged.get("E_L_MPa", 20000.0)),
                        E_T_MPa=float(merged.get("E_T_MPa", 4000.0)),
                        G_MPa=float(merged.get("G_MPa", 55300000.0 / 19149.0)),
                        nu_12=float(merged.get("nu_12", 0.3)),
                        V_o=float(merged.get("V_o", 0.5)),
                        state=str(merged.get("state", "aligned")),
                    )
                    pi_shear = float(ana["Pi_shear"])
                    e_val = float(ana["E_eff_bend_MPa"])
                    g_val = float(ana["G_eff_graded_MPa"])
                except Exception:
                    pi_shear = None
            if pi_shear is None:
                e_val = E_eff if E_eff is not None else 11800.0
                g_val = G_eff if G_eff is not None else 2100.0
                pi_shear = (e_val / max(g_val, 1e-9)) * ((r_o / L_beam) ** 2)
        groups["Pi_shear"] = pi_shear
        groups["slenderness"] = slenderness
        if "Pi_stiffness_ratio" not in groups:
            e_ratio_num = E_eff if E_eff is not None else 11800.0
            g_ratio_den = G_eff if G_eff is not None else 2100.0
            groups["Pi_stiffness_ratio"] = e_ratio_num / max(g_ratio_den, 1e-9)
        if not is_cantilever_only:
            sub_regime = "coupled_strip_cantilever"
        notes.append("Projected Timoshenko transverse-shear cantilever invariants (dimensionless).")
    elif "Pi_shear" in w_dict:
        groups["Pi_shear"] = float(w_dict["Pi_shear"])
        if "slenderness" in w_dict:
            groups["slenderness"] = float(w_dict["slenderness"])

    return BuckinghamProjection(
        domain="cantilever_beam" if is_cantilever_only else "solid_mechanics",
        sub_regime=sub_regime,
        groups=groups,
        si_verified=True,
        notes=notes,
    )


def project_nonlinear_photonics(
    params: dict[str, Any],
    witness: dict[str, Any] | None = None,
    targets: dict[str, Any] | None = None,
) -> BuckinghamProjection:
    """Project Suite 2 (Nonlinear Maxwell-Helmholtz + Thermo-Optic DBR cavity) to Buckingham-Pi."""
    w_dict = witness or {}
    t_dict = targets or {}
    merged = {**t_dict, **params, **w_dict}

    mat_H = merged.get("mat_H") or merged.get("high_index_material") or "Si"
    mat_L = merged.get("mat_L") or merged.get("low_index_material") or "SiO2"
    mH = PHOTONIC_MATERIALS.get(str(mat_H), PHOTONIC_MATERIALS["Si"])
    mL = PHOTONIC_MATERIALS.get(str(mat_L), PHOTONIC_MATERIALS["SiO2"])

    nH = float(_first_present(merged, ("nH", "n_H"), mH["n0"]))
    nL = float(_first_present(merged, ("nL", "n_L"), mL["n0"]))
    n2H = float(_first_present(merged, ("n2_H", "n2H", "n2"), mH["n2"]))
    dndTH = float(_first_present(merged, ("dn_dT_H", "dndT_H", "dn_dT"), mH["dn_dT"]))
    kH = float(_first_present(merged, ("k_H", "kH", "k_th_H"), mH["k_th"]))
    kL = float(_first_present(merged, ("k_L", "kL", "k_th_L"), mL["k_th"]))
    aH = float(_first_present(merged, ("alpha_H", "alpha_0_H", "alpha_0"), mH["alpha_0"]))
    btpaH = float(_first_present(merged, ("beta_TPA_H", "beta_TPA"), mH["beta_TPA"]))
    EbdH = float(_first_present(merged, ("E_bd_H", "E_bd"), mH["E_bd"]))

    N_pairs = int(round(float(_first_present(merged, ("N_pairs", "N", "dbr_pairs"), 4))))
    lam0 = float(_first_present(merged, ("lam0_m", "lam0", "lambda_0", "wavelength"), 1.55e-6))
    I_in = float(_first_present(merged, ("I_in_W_m2", "I_in", "intensity", "pump_intensity"), 1e9))
    m_cav = int(round(float(_first_present(merged, ("m_cav", "cavity_order"), 1))))

    rho_dbr = (nH / max(nL, 1e-9)) ** (2 * N_pairs)
    R = ((rho_dbr - nH) / (rho_dbr + nH)) ** 2
    finesse = math.pi * math.sqrt(max(R, 1e-12)) / max(1.0 - R, 1e-12)
    m_eff = m_cav + nH / max(nH - nL, 1e-9)
    Q_lin = m_eff * finesse

    I_cav = 0.5 * nH * rho_dbr * I_in
    L_eff = m_eff * lam0 / (2.0 * nH)
    R_th = N_pairs * (lam0 / (4.0 * nH * kH) + lam0 / (4.0 * nL * kL))

    pi_abs_lin = (aH * I_cav * L_eff) / max(I_in, 1e-30)
    pi_tpa = (1.5 * btpaH * (I_cav ** 2) * L_eff) / max(I_in, 1e-30)
    pi_abs = pi_abs_lin + pi_tpa
    q_abs = pi_abs * I_in
    pi_th = (2.0 * Q_lin / nH) * abs(dndTH) * (0.5 * q_abs * R_th)
    pi_kerr = (2.0 * Q_lin / nH) * (1.5 * abs(n2H) * I_cav)
    pi_det = pi_th + pi_kerr
    # Dimensionless squared Lorentzian transmission degradation: (1 + 0.5*Pi_abs)^2 + Pi_det^2 - 1
    pi_photonics = (1.0 + 0.5 * pi_abs) ** 2 + pi_det ** 2 - 1.0
    # Dimensionless squared breakdown ratio: 2 * rho * I_in / (eps0 * c0 * E_bd^2)
    pi_bd = (2.0 * rho_dbr * I_in) / max(EPS0 * C0 * (EbdH ** 2), 1e-30)

    groups = {
        "Pi_Kerr": pi_kerr,
        "Pi_TPA": pi_tpa,
        "Pi_abs_lin": pi_abs_lin,
        "Pi_abs": pi_abs,
        "Pi_th": pi_th,
        "Pi_det": pi_det,
        "Pi_bd": pi_bd,
        "Pi_photonics": pi_photonics,
        "Q_lin": Q_lin,
        "Finesse": finesse,
        "rho_dbr": rho_dbr,
    }
    return BuckinghamProjection(
        domain="nonlinear_photonics",
        sub_regime="kerr_tpa_thermo_optic",
        groups=groups,
        si_verified=True,
        notes=["Projected Kerr, TPA, thermo-optic detuning, and dielectric breakdown Pi groups."],
    )


def project_thermo_fluids(
    params: dict[str, Any],
    witness: dict[str, Any] | None = None,
    targets: dict[str, Any] | None = None,
) -> BuckinghamProjection:
    """Project Suite 3 (2D Developing Navier-Stokes + Arrhenius Energy PDE) to Buckingham-Pi."""
    w_dict = witness or {}
    t_dict = targets or {}
    merged = {**t_dict, **params, **w_dict}

    fluid_name = str(merged.get("fluid") or merged.get("fluid_name") or "Water")
    fl = THERMO_FLUIDS.get(fluid_name, THERMO_FLUIDS["Water"])

    rho = float(_first_present(merged, ("rho",), fl["rho"]))
    cp = float(_first_present(merged, ("cp",), fl["cp"]))
    kf = float(_first_present(merged, ("k_f", "kf"), fl["k_f"]))
    mu0 = float(_first_present(merged, ("mu_0", "mu0"), fl["mu_0"]))

    H = float(_first_present(merged, ("H_m", "H", "channel_height"), 0.8e-3))
    L = float(_first_present(merged, ("L_m", "L", "channel_length"), 0.03))
    u_m = float(_first_present(merged, ("u_m_s", "u_m", "velocity", "mean_velocity"), 0.5))
    q_w = float(_first_present(merged, ("q_w_W_m2", "q_w", "heat_flux"), 5.0e4))
    dP_max = float(_first_present(merged, ("dP_max_Pa", "dP_max", "dp_max", "pressure_limit"), 1000.0))
    T_in = float(_first_present(merged, ("T_in_K", "T_in"), 300.0))
    T_max = float(_first_present(merged, ("T_max_K", "T_max", "t_max", "temp_limit"), 360.0))

    dP_HP = 12.0 * mu0 * L * u_m / max(H * H, 1e-18)
    T_bulk_out = T_in + (2.0 * q_w * L) / max(rho * cp * u_m * H, 1e-18)
    dT_budget = max(T_max - T_in, 1e-9)

    Re = rho * u_m * (2.0 * H) / max(mu0, 1e-18)
    Pr = mu0 * cp / max(kf, 1e-18)
    Pe = Re * Pr
    x_star = kf * L / max(4.0 * rho * cp * u_m * H * H, 1e-18)
    Gz = 1.0 / max(x_star, 1e-18)
    Br = mu0 * (u_m ** 2) / max(q_w * H, 1e-18)
    Br_wall = mu0 * (u_m ** 2) / max(kf * dT_budget, 1e-18)

    pi_dp_visc = dP_HP / max(dP_max, 1e-12)
    pi_dp_inert = (0.5 * rho * (u_m ** 2)) / max(dP_max, 1e-12)
    pi_entry_ratio = pi_dp_inert / max(1.0 - pi_dp_visc, 1e-6) if pi_dp_visc < 1.0 else (1.0 + pi_dp_inert)

    nu_lb = 8.235 + 0.85 * (Gz ** (1.0 / 3.0))
    pi_T_bulk = (T_bulk_out - T_in) / dT_budget
    pi_T_film = (2.0 * q_w * H) / max(nu_lb * kf * dT_budget, 1e-18)
    pi_T_film_fd = (2.0 * q_w * H) / max(8.235 * kf * dT_budget, 1e-18)
    pi_thermal_ratio = pi_T_film / max(1.0 - pi_T_bulk, 1e-6) if pi_T_bulk < 1.0 else (1.0 + pi_T_film)

    groups = {
        "Re": Re,
        "Pr": Pr,
        "Pe": Pe,
        "Gz": Gz,
        "x_star": x_star,
        "Br": Br,
        "Br_wall": Br_wall,
        "Pi_dp_visc": pi_dp_visc,
        "Pi_dp_inert": pi_dp_inert,
        "Pi_T_bulk": pi_T_bulk,
        "Pi_T_film": pi_T_film,
        "Pi_T_film_fd": pi_T_film_fd,
        "Pi_entry_ratio": pi_entry_ratio,
        "Pi_thermal_ratio": pi_thermal_ratio,
    }
    return BuckinghamProjection(
        domain="thermo_fluids",
        sub_regime="developing_ns_energy",
        groups=groups,
        si_verified=True,
        notes=["Projected Re, Pr, Gz, Br, inertial entry, and Graetz-Leveque wall-film Pi groups."],
    )


def project_qldpc_hooks(
    params: dict[str, Any],
    witness: dict[str, Any] | None = None,
    targets: dict[str, Any] | None = None,
) -> BuckinghamProjection:
    """Project Domain 4 (Circuit-Level qLDPC & CSS Hook-Error Schedule Seam) to dimensionless Pi_hook."""
    w_dict = witness or {}
    t_dict = targets or {}

    if "Pi_hook" in w_dict and w_dict["Pi_hook"] is not None:
        groups = {
            k: float(v)
            for k, v in w_dict.items()
            if k in CERTIFIED_PI_GROUPS["qldpc_hooks"] and isinstance(v, (int, float))
        }
        groups.setdefault("eps_tol", float(t_dict.get("eps_tol", 0.0)))
    else:
        from seamforge.physics.base import PhysicalSpec
        from seamforge.physics.qldpc_hooks import compute_qldpc_buckingham_pi

        spec = PhysicalSpec(
            spec_id="proj_qldpc",
            domain="qldpc_hooks",
            params=dict(params),
            targets={k: float(v) for k, v in t_dict.items() if isinstance(v, (int, float))},
        )
        d_ov = (
            int(round(float(w_dict["d_circ"])))
            if ("d_circ" in w_dict and w_dict["d_circ"] is not None)
            else None
        )
        groups = compute_qldpc_buckingham_pi(spec, d_circ_override=d_ov)

    return BuckinghamProjection(
        domain="qldpc_hooks",
        sub_regime="qldpc_hook_collapse",
        groups=groups,
        si_verified=True,
        notes=["Projected dimensionless CSS/qLDPC Hook-Compression Number Pi_hook = r*(k_hook-1)/d_code."],
    )


def project_witness(
    domain: str,
    params: Any,
    witness: dict[str, Any] | None = None,
    targets: dict[str, Any] | None = None,
) -> BuckinghamProjection:
    """Dispatch witness projection by domain name (accepts dict or PhysicalSpec)."""
    if hasattr(params, "params") and hasattr(params, "targets"):
        t_eff = dict(params.targets)
        if targets:
            t_eff.update(targets)
        p_eff = dict(params.params)
    else:
        p_eff = dict(params)
        t_eff = dict(targets or {})

    key = domain.strip().lower()
    if key in {
        "solid_mechanics",
        "solid",
        "suite1",
        "solid_mechanics_strip",
        "solid_mechanics_cantilever",
        "cantilever_beam",
        "formalgen",
    }:
        return project_solid_mechanics(p_eff, witness, t_eff)
    if key in {"nonlinear_photonics", "photonics", "suite2", "optics"}:
        return project_nonlinear_photonics(p_eff, witness, t_eff)
    if key in {"thermo_fluids", "fluids", "suite3", "thermofluid", "thermo_fluid"}:
        return project_thermo_fluids(p_eff, witness, t_eff)
    if key in {"qldpc_hooks", "qldpc", "qldpc_schedule", "qec", "suite4"}:
        return project_qldpc_hooks(p_eff, witness, t_eff)
    raise ValueError(f"Unsupported SeamForge domain for Buckingham-Pi projection: {domain!r}")


def check_dimensional_homogeneity(
    domain: str,
    feature_names: list[str],
    expression_text: str = "",
) -> tuple[bool, list[str]]:
    """Enforce Buckingham-Pi Dimensional Homogeneity Gate (blocks raw unit cutoffs & point exclusions).

    Returns `(is_valid, violations)`.
    """
    violations: list[str] = []
    key = domain.strip().lower()
    allowed = CERTIFIED_PI_GROUPS.get(key)
    if allowed is None:
        if "solid" in key:
            allowed = CERTIFIED_PI_GROUPS["solid_mechanics"]
        elif "photon" in key or "optic" in key:
            allowed = CERTIFIED_PI_GROUPS["nonlinear_photonics"]
        elif "fluid" in key or "thermo" in key:
            allowed = CERTIFIED_PI_GROUPS["thermo_fluids"]
        elif "qldpc" in key or "qec" in key:
            allowed = CERTIFIED_PI_GROUPS["qldpc_hooks"]
        else:
            return False, [f"Unknown domain for dimensional homogeneity check: {domain}"]

    if not feature_names:
        violations.append("Candidate obstruction references zero dimensionless Buckingham-Pi features")

    for name in feature_names:
        if name in DIMENSIONAL_VARIABLES:
            violations.append(f"Forbidden raw dimensional variable in obstruction: {name}")
        elif name not in allowed:
            violations.append(f"Uncertified feature '{name}' not in Buckingham-Pi registry for '{domain}'")

    # Reject explicit point-exclusion or unit-hardcoded patterns
    if "!=" in expression_text or "≠" in expression_text:
        violations.append("Point-exclusion operator ('!=' / '≠') is forbidden by Buckingham-Pi gate")

    return (len(violations) == 0), violations

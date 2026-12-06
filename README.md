# mathoverflow-495980: Nonvanishing Cusp Periods of Old Modular Forms Along Prime-Power Orbits

[![CI](../../actions/workflows/ci.yml/badge.svg)](../../actions/workflows/ci.yml)

This repository contains a self-contained Lean 4 and Mathlib formalization
(`Mathoverflow495980.lean`, 7,829 lines over a single Mathlib import) and an
accompanying 24-page AMS paper (`paper/mathoverflow_495980.pdf`, source
`paper/mathoverflow_495980.tex`) resolving
[MathOverflow Question 495980](https://mathoverflow.net/questions/495980)
(*Zero periods of old modular forms*, asked June 10, 2025 by `yhb`) and its
follow-up question for general weight-2 newforms in the negative, while also
explaining the ubiquitous small-denominator vanishing phenomenon.

## Problem and Main Results

Let `K = Q(sqrt(-3))` with ring of integers `Z[omega]` (`omega = (-1 + i sqrt(3)) / 2`),
let `p` be a rational prime splitting in `K` with prime factor `varpi in Z[omega]`,
let `psi` be the algebraic Hecke character of the complex-multiplication
elliptic curve `E : y^2 = x^3 + varpi^2 / 4` over `K`, and let `f` be the
resulting weight-2 Hecke theta newform in `S_2^{new}(Gamma_0(N), chi)` (with
cubic Nebentypus `chi`, hence in `S_2(Gamma_1(N))`). Question 495980 asks why
for every `gamma in Gamma_1(N)` there appears to exist an integer `k in Z` such
that the oldform period integral `int_0^{gamma 0} f(p^k tau) dtau` vanishes,
and whether the same holds for general weight-2 newforms.

Building on classical modular-symbol and Hecke-character ideas (Manin 1972,
Mazur and Swinnerton-Dyer 1974, Li 1975, Mazur 1977, Shimura 1977, Atkin and
Li 1978, Stevens 1982, Gross and Zagier 1986, Ash, Ginzburg, and Rallis 1993,
Merel 1994, Silverman 1994, and Cremona 1997), we prove completely from first
principles:

1. **Universal positive-exponent vanishing law**
   (`oldformCuspPeriod_integrable_and_horizontal_limit`,
   `oldformCuspPeriod_vanishes_of_power_congruent_one`): for any cusp form
   `f in S_2(Gamma_0(N), chi)` (`N >= 2`), prime `p`, and
   `gamma = [[a, b], [c, d]] in Gamma_1(N)`, if `b = p^e b_0` and
   `p^j b_0 = 1 (mod d)` for some `j >= 0` (in particular whenever `p` is a
   primitive root modulo `|d|`), then `int_0^{gamma 0} f(p^{j - e} tau) dtau = 0`.
2. **CM newform at `p = 7`, exact level `189`, and nonzero period `Omega`**
   (`heckeChar7_cm_curve_character`, `heckeTheta7_newform`,
   `heckeTheta7Conj_newform`, `cmFundamentalPeriod_ne_zero`): for `p = 7` with
   split factors `varpi = 1 + 3 * omega` and `conj(varpi) = -2 - 3 * omega`,
   `psi` has exact conductor `(3 * varpi)` and matches the Frobenius trace of
   `E` at every good prime via Jacobi sums and Eisenstein cubic reciprocity;
   direct two-dimensional Jacobi theta inversion establishes that `f_psi` lies
   in `S_2^{new}(Gamma_0(189), eps_7)` of exact minimal level `189` with
   `Omega = -i sqrt(3) L(f_psi, 1) != 0`.
3. **288 twisted Manin symbols, 3-adic Eisenstein coboundary, and finite-orbit
   criterion** (`heckeTheta7_modular_symbol_and_coboundary`,
   `heckeTheta7_rational_period_dichotomy`, `heckeTheta7_oldform_zero_period_iff`):
   over a 96-element Atkin--Lehner--twist quotient of `P^1(Z / 189 Z)`, every
   rational period `2 pi i int_0^r f_psi(tau) dtau` lies in `Z[omega] Omega`
   when `7` does not divide `den(r)` and in
   `((-1 - 2 * omega) / 3 + Z[omega]) Omega` (hence is nonzero) when `7`
   divides `den(r)`. Consequently no exponent `k < -v_7(b)` ever produces a
   zero period, and vanishing reduces to checking `0 <= j < |d|`.
4. **Unconditional CM counterexamples and sharp optimality**
   (`heckeTheta7_gammaMinPos_all_nonzero`,
   `heckeTheta7_infinite_counterexample_family`,
   `heckeTheta7Conj_gammaMinNeg_all_nonzero`,
   `heckeTheta7_gammaMinAbs_and_sharp_optimality`,
   `mathoverflow_495980_disproof`): for
   `gamma_min^+ = [[190, 51], [7749, 2080]] in Gamma_1(189)` (and every
   `T^m gamma_min^+`, `m in Z`, as well as `gamma_min^-` for `f_{conj(psi)}`)
   and `gamma_min^{abs} = [[11152, 121], [-156681, -1700]] in Gamma_1(189)`,
   the period `int_0^{gamma 0} f_psi(7^k tau) dtau` is nonzero for every
   `k in Z`, whereas a zero period exists for every `gamma in Gamma_1(189)`
   satisfying `|d| < 1700` or `0 < d < 2080`.
5. **General weight-2 newform counterexample at level `11`**
   (`newform11_is_weight_two_newform`,
   `newform11_gamma11_exact_periods_and_disproof`): for the non-CM newform
   `f_11(tau) = eta(tau)^2 eta(11 tau)^2 in S_2^{new}(Gamma_0(11))` and
   `gamma_11 = [[23, 5], [55, 12]] in Gamma_1(11)`, the normalized periods
   `2 pi i * 11^k int_0^{5/12} f_11(11^k tau) dtau` take only the three nonzero
   values `-(5/2) Omega_11^+ +- i Omega_11^-` (`k >= 0`) and
   `(13/10) Omega_11^+ + i Omega_11^-` (`k < 0`).

## Exported Theorems in `Mathoverflow495980.lean`

| Theorem | Line | Paper Reference |
| --- | ---: | --- |
| `split_prime_seven_factors` | `#L1554` | Section 2.1 |
| `eps7_cubic_dirichlet_char` | `#L1559` | Section 2.1 |
| `heckeChar7_cm_curve_character` | `#L1589` | Theorem 1.2(1), Propositions 2.2--2.3 |
| `heckeChar7_minimal_model_all_good_primes` | `#L1650` | Theorem 1.2(1), Proposition 2.3 |
| `heckeChar7Conj_cm_curve_character` | `#L1659` | Theorem 1.2(3), Section 2.2 |
| `heckeCoeff7_multiplicative` | `#L1695` | Section 2.3, Table 1 |
| `heckeTheta7_newform` | `#L3303` | Theorem 1.2(2), Propositions 3.1--3.2 |
| `heckeTheta7Conj_newform` | `#L3309` | Theorem 1.2(3), Propositions 3.1--3.2 |
| `heckeTheta7_shift_and_gamma0_63` | `#L3319` | Proposition 3.1(4) |
| `cmFundamentalPeriod_ne_zero` | `#L3329` | Theorem 1.2(4), Proposition 3.3 |
| `oldformCuspPeriod_integrable_and_horizontal_limit` | `#L3785` | Theorem 1.1(1) |
| `oldformCuspPeriod_vanishes_of_power_congruent_one` | `#L3844` | Theorem 1.1(2) |
| `heckeTheta7_modular_symbol_and_coboundary` | `#L4710` | Theorem 1.3(1), Proposition 4.1 |
| `heckeTheta7_rational_period_dichotomy` | `#L4802` | Theorem 1.3(2) |
| `heckeTheta7_oldform_zero_period_iff` | `#L4864` | Theorem 1.3(3) |
| `heckeTheta7_gammaMinPos_all_nonzero` | `#L4998` | Theorem 1.4(1), Table 2 |
| `heckeTheta7_infinite_counterexample_family` | `#L5008` | Theorem 1.4(1) |
| `heckeTheta7Conj_gammaMinNeg_all_nonzero` | `#L5045` | Theorem 1.4(1) |
| `heckeTheta7_gammaMinAbs_and_sharp_optimality` | `#L5384` | Theorem 1.4(2), Tables 3--4 |
| `newform11_is_weight_two_newform` | `#L7781` | Proposition 6.1 |
| `newform11_gamma11_exact_periods_and_disproof` | `#L7792` | Theorem 1.4(3), Table 5 |
| `mathoverflow_495980_disproof` | `#L7809` | Theorem 1.4 |

## Repository Layout

- `Mathoverflow495980.lean` -- complete self-contained Lean 4 proof (7,829
  lines, sole import `Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable`,
  64 public definitions, 22 exported theorems, zero `sorry`, strictly
  `[propext, Classical.choice, Quot.sound]`).
- `Challenge.lean` -- standalone pure-Mathlib specification (694 lines) of all
  64 public definitions and all 22 exported theorem statements.
- `Solution.lean` -- module wrapper re-exporting `Mathoverflow495980`.
- `comparator.json` -- kernel-verification configuration for
  `leanprover/comparator` (`enable_nanoda: true`) across all 22 theorems.
- `formalization.yaml` -- Palomar `v0.4` metadata and 1-to-1 statement
  alignment manifest.
- `paper/mathoverflow_495980.tex`, `paper/mathoverflow_495980.pdf` --
  self-contained 24-page AMS LaTeX paper and compiled PDF.

## Building and Verification

```bash
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
python3 scripts/check-lean-sources.py
./scripts/verify-comparator.sh
```

## Authors, License, and Registry

Authored by Shubham Milind Phal and Gemini (Google DeepMind) and released under
the Apache License, Version 2.0 (`LICENSE`). Prepared for Palomar Registry
submission at https://submit.palomar-registry.org/

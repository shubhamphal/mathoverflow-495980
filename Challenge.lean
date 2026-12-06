module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable

@[expose] public section

namespace Mathoverflow495980

/-- Addition in the ring of Eisenstein integers `Z[omega]` (`omega = (-1 + i * sqrt(3)) / 2`),
represented in coordinates `(a, b) |-> a + b * omega` as the ring of integers of `Q(sqrt(-3))`. -/
def eisensteinAdd (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 + y.1, x.2 + y.2)

/-- Subtraction in the ring of Eisenstein integers `Z[omega]`. -/
def eisensteinSub (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - y.1, x.2 - y.2)

/-- Multiplication in `Z[omega]`, using `omega^2 + omega + 1 = 0`. -/
def eisensteinMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Galois conjugation `conj(a + b * omega) = (a - b) - b * omega` on `Z[omega]`. -/
def eisensteinConj (x : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 - x.2, -x.2)

/-- Field norm `N_{K/Q}(a + b * omega) = a^2 - a * b + b^2` on `Z[omega]`. -/
def eisensteinNorm (x : ℤ × ℤ) : ℤ :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Unit predicate `N(u) = 1` on `Z[omega]`. -/
def IsEisensteinUnit (u : ℤ × ℤ) : Prop :=
  eisensteinNorm u = 1

/-- Divisibility in `Z[omega]`. -/
def EisensteinDvd (x y : ℤ × ℤ) : Prop :=
  ∃ z : ℤ × ℤ, y = eisensteinMul x z

/-- Coprimality in `Z[omega]`: every common divisor is a unit. -/
def EisensteinCoprime (x y : ℤ × ℤ) : Prop :=
  ∀ d : ℤ × ℤ, EisensteinDvd d x → EisensteinDvd d y → IsEisensteinUnit d

/-- Prime elements of `Z[omega]` (generators of nonzero prime ideals of `O_K`). -/
def IsEisensteinPrime (pi : ℤ × ℤ) : Prop :=
  pi ≠ (0, 0) ∧ ¬ IsEisensteinUnit pi ∧
    ∀ x y : ℤ × ℤ, EisensteinDvd pi (eisensteinMul x y) →
      EisensteinDvd pi x ∨ EisensteinDvd pi y

/-- The primitive cube root of unity `omega = (-1 + i * sqrt(3)) / 2` in `C`. -/
noncomputable def omegaComplex : ℂ :=
  ((-1 : ℂ) + Complex.I * (Real.sqrt 3 : ℂ)) / 2

/-- Canonical embedding `Z[omega] -> C` sending `(a, b)` to `a + b * omega`. -/
noncomputable def eisensteinToComplex (x : ℤ × ℤ) : ℂ :=
  (x.1 : ℂ) + (x.2 : ℂ) * omegaComplex

/-- A rational prime `p` splits in `K = Q(sqrt(-3))` with prime factor `varpi` in `Z[omega]`: `p`
is unramified (`p != 3`) and `N_{K/Q}(varpi) = p`. -/
def IsSplitPrimeFactor (p : ℕ) (varpi : ℤ × ℤ) : Prop :=
  Nat.Prime p ∧ p ≠ 3 ∧ eisensteinNorm varpi = (p : ℤ)

/-- Residue quotient `Z[omega] / (pi)` modulo an Eisenstein integer `pi`. -/
def EisensteinRes (pi : ℤ × ℤ) : Type :=
  Quot fun x y : ℤ × ℤ => EisensteinDvd pi (eisensteinSub x y)

/-- Affine points over `Z[omega] / (pi)` of the CM elliptic curve `E : y^2 = x^3 + varpi^2 / 4`,
written as `4 * y^2 = 4 * x^3 + varpi^2 (mod pi)` for `pi` not dividing `6 * varpi`. -/
def IsCMCurveAffinePoint (varpi pi : ℤ × ℤ) (P : EisensteinRes pi × EisensteinRes pi) : Prop :=
  ∃ x y : ℤ × ℤ,
    P.1 = Quot.mk _ x ∧ P.2 = Quot.mk _ y ∧
    EisensteinDvd pi
      (eisensteinSub
        (eisensteinMul (4, 0) (eisensteinMul y y))
        (eisensteinAdd
          (eisensteinMul (4, 0) (eisensteinMul x (eisensteinMul x x)))
          (eisensteinMul varpi varpi)))

/-- Number of affine `(Z[omega] / (pi))`-rational points of `E : y^2 = x^3 + varpi^2 / 4`. -/
noncomputable def cmCurveAffineCount (varpi pi : ℤ × ℤ) : ℕ :=
  Nat.card { P : EisensteinRes pi × EisensteinRes pi // IsCMCurveAffinePoint varpi pi P }

/-- Affine points over `Z[omega] / (pi)` of the isomorphic global integral Weierstrass model
`y^2 + varpi * y = x^3` (obtained via `y |-> y + varpi / 2`, smooth at all `pi` not dividing
`3 * varpi`, including the inert prime `(2)`). -/
def IsCMCurveMinimalAffinePoint (varpi pi : ℤ × ℤ)
    (P : EisensteinRes pi × EisensteinRes pi) : Prop :=
  ∃ x y : ℤ × ℤ,
    P.1 = Quot.mk _ x ∧ P.2 = Quot.mk _ y ∧
    EisensteinDvd pi
      (eisensteinSub
        (eisensteinAdd (eisensteinMul y y) (eisensteinMul varpi y))
        (eisensteinMul x (eisensteinMul x x)))

/-- Number of affine `(Z[omega] / (pi))`-rational points of `y^2 + varpi * y = x^3`. -/
noncomputable def cmCurveMinimalAffineCount (varpi pi : ℤ × ℤ) : ℕ :=
  Nat.card { P : EisensteinRes pi × EisensteinRes pi // IsCMCurveMinimalAffinePoint varpi pi P }

/-- Algebraic Hecke character `psi` of exact conductor `(fcond)` associated to the CM elliptic
curve `E : y^2 = x^3 + varpi^2 / 4` over `K = Q(sqrt(-3))`. -/
def IsCMCurveHeckeCharacter (varpi fcond : ℤ × ℤ) (psi : ℤ × ℤ → ℂ) : Prop :=
  fcond ≠ (0, 0) ∧
    psi (1, 0) = 1 ∧
    (∀ x y : ℤ × ℤ, psi (eisensteinMul x y) = psi x * psi y) ∧
    (∀ u : ℤ × ℤ, IsEisensteinUnit u → psi u = 1) ∧
    (∀ x : ℤ × ℤ, ¬ EisensteinCoprime x fcond → psi x = 0) ∧
    (∀ x : ℤ × ℤ, EisensteinDvd fcond (eisensteinSub x (1, 0)) →
      psi x = eisensteinToComplex x) ∧
    (∀ f' : ℤ × ℤ, EisensteinDvd f' fcond → ¬ EisensteinDvd fcond f' →
      ¬ ∀ x : ℤ × ℤ, EisensteinCoprime x fcond →
        EisensteinDvd f' (eisensteinSub x (1, 0)) → psi x = eisensteinToComplex x) ∧
    ∀ pi : ℤ × ℤ, IsEisensteinPrime pi →
      ¬ EisensteinDvd pi (eisensteinMul (6, 0) varpi) →
      ((cmCurveAffineCount varpi pi : ℤ) : ℂ) =
        (eisensteinNorm pi : ℂ) - (psi pi + starRingEnd ℂ (psi pi))

/-- Fourier coefficients `a_n = (1 / 6) * sum_{N(x) = n} psi(x)` of the Hecke theta series of
`psi`. -/
def IsHeckeThetaCoeffs (psi : ℤ × ℤ → ℂ) (a : ℕ → ℂ) : Prop :=
  a 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n →
      (6 : ℂ) * a n =
        ∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
            (fun x => eisensteinNorm x = (n : ℤ)),
          psi x

/-- The complex upper half-plane `H = {tau in C : Im(tau) > 0}`. -/
def UpperHalfPlaneSet : Set ℂ :=
  {tau : ℂ | 0 < tau.im}

/-- Explicit `2 x 2` integer matrix `[[a, b], [c, d]]`. -/
def mat2 (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

/-- Membership in `SL_2(Z)`. -/
def IsSL2Z (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  gamma 0 0 * gamma 1 1 - gamma 0 1 * gamma 1 0 = 1

/-- Membership in the Hecke congruence subgroup `Gamma_0(N)`. -/
def InGamma0 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  IsSL2Z gamma ∧ (N : ℤ) ∣ gamma 1 0

/-- Membership in the congruence subgroup `Gamma_1(N)`. -/
def InGamma1 (N : ℕ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  InGamma0 N gamma ∧ (N : ℤ) ∣ (gamma 0 0 - 1) ∧ (N : ℤ) ∣ (gamma 1 1 - 1)

/-- Fractional linear action `gamma * tau = (a * tau + b) / (c * tau + d)` on `C`. -/
noncomputable def moebiusAct (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 0 0 : ℂ) * tau + (gamma 0 1 : ℂ)) / ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ))

/-- Weight-`2` slash operator `(f |_2 gamma)(tau) = (c * tau + d)^(-2) * f(gamma * tau)`. -/
noncomputable def slashTwo (f : ℂ → ℂ) (gamma : Matrix (Fin 2) (Fin 2) ℤ) (tau : ℂ) : ℂ :=
  ((gamma 1 0 : ℂ) * tau + (gamma 1 1 : ℂ)) ^ (-2 : ℤ) * f (moebiusAct gamma tau)

/-- Dirichlet character `chi : Z -> C` modulo `N >= 1`. -/
def IsDirichletCharMod (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  1 ≤ N ∧
    chi 1 = 1 ∧
    (∀ a b : ℤ, chi (a * b) = chi a * chi b) ∧
    (∀ a : ℤ, chi (a + (N : ℤ)) = chi a) ∧
    ∀ a : ℤ, ¬ Int.gcd a (N : ℤ) = 1 → chi a = 0

/-- Dirichlet character `chi` modulo `N` of exact multiplicative order `3` (cubic Nebentypus). -/
def IsCubicDirichletChar (N : ℕ) (chi : ℤ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    (∀ a : ℤ, Int.gcd a (N : ℤ) = 1 → chi a ^ 3 = 1) ∧
    ∃ a : ℤ, Int.gcd a (N : ℤ) = 1 ∧ chi a ≠ 1

/-- Holomorphic weight-`2` cusp form in `S_2(Gamma_0(N), chi)` (hence in `S_2(Gamma_1(N))`). -/
def IsWeightTwoCuspForm (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) : Prop :=
  IsDirichletCharMod N chi ∧
    DifferentiableOn ℂ f UpperHalfPlaneSet ∧
    (∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, InGamma0 N gamma →
      ∀ tau ∈ UpperHalfPlaneSet, slashTwo f gamma tau = chi (gamma 1 1) * f tau) ∧
    ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, IsSL2Z gamma →
      ∃ C c y0 : ℝ, 0 < C ∧ 0 < c ∧ 0 < y0 ∧
        ∀ tau ∈ UpperHalfPlaneSet, y0 ≤ tau.im →
          ‖slashTwo f gamma tau‖ ≤ C * Real.exp (-c * tau.im)

/-- Convergent Fourier expansion `f(tau) = sum_{n >= 0} a_n * exp(2 * pi * i * n * tau)` on `H`. -/
def HasFourierExpansion (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ tau ∈ UpperHalfPlaneSet,
    HasSum (fun n : ℕ => a n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau))
      (f tau)

/-- Normalized weight-`2` Hecke eigenform in `S_2(Gamma_0(N), chi)`. -/
def IsNormalizedHeckeEigenform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsWeightTwoCuspForm N chi f ∧
    HasFourierExpansion f a ∧
    a 0 = 0 ∧
    a 1 = 1 ∧
    (∀ m n : ℕ, Nat.Coprime m n → a (m * n) = a m * a n) ∧
    ∀ q k : ℕ, Nat.Prime q →
      a (q ^ (k + 2)) = a q * a (q ^ (k + 1)) - chi (q : ℤ) * (q : ℂ) * a (q ^ k)

/-- Weight-`2` newform of exact minimal level `N` and Nebentypus `chi` (Atkin--Lehner--Li). -/
def IsWeightTwoNewform (N : ℕ) (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ) : Prop :=
  IsNormalizedHeckeEigenform N chi f a ∧
    ∀ M : ℕ, M ∣ N → M < N →
      ∀ (chi' : ℤ → ℂ) (g : ℂ → ℂ) (b : ℕ → ℂ),
        IsNormalizedHeckeEigenform M chi' g b →
        ¬ ∀ n : ℕ, Nat.Coprime n N → b n = a n

/-- Rational cusp `gamma * 0 = b / d` for `gamma = [[a, b], [c, d]]`. -/
def cuspRational (gamma : Matrix (Fin 2) (Fin 2) ℤ) : ℚ :=
  (gamma 0 1 : ℚ) / (gamma 1 1 : ℚ)

/-- Oldform cusp period integral `int_0^r f(p^k * tau) dtau` along vertical upper-half-plane
geodesics from `0` and `r` to `i * infty`. -/
noncomputable def oldformCuspPeriod (f : ℂ → ℂ) (p : ℕ) (k : ℤ) (r : ℚ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ),
    Complex.I *
      (f ((((p : ℝ) ^ k * y : ℝ) : ℂ) * Complex.I) -
        f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((r : ℂ) + (y : ℂ) * Complex.I)))

/-- Normalized cusp period `P_f(r) = 2 * pi * i * int_0^r f(tau) dtau`. -/
noncomputable def normalizedPeriod (f : ℂ → ℂ) (r : ℚ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I *
    ∫ y in Set.Ioi (0 : ℝ),
      Complex.I * (f ((y : ℂ) * Complex.I) - f ((r : ℂ) + (y : ℂ) * Complex.I))

/-- Primary split Eisenstein factor `varpi = 1 + 3 * omega` of `p = 7` (`N(varpi) = 7`). -/
def varpi7 : ℤ × ℤ :=
  (1, 3)

/-- Conjugate split Eisenstein factor `conj(varpi) = -2 - 3 * omega` of `p = 7`. -/
def varpi7Conj : ℤ × ℤ :=
  (-2, -3)

/-- Exact conductor generator `3 * varpi = 3 + 9 * omega` (`N = 63`, modular level `189`). -/
def conductor7 : ℤ × ℤ :=
  (3, 9)

/-- Conjugate exact conductor generator `3 * conj(varpi) = -6 - 9 * omega` (`N = 63`). -/
def conductor7Conj : ℤ × ℤ :=
  (-6, -9)

/-- Eisenstein-integer values of the primitive even cubic Dirichlet character `eps_7` modulo `7`
(`eps_7(3) = omega^2`, `eps_7(2) = omega`, `eps_7(u) = conj((u / varpi)_3)`). -/
def eps7Int (u : ℤ) : ℤ × ℤ :=
  if u % 7 = 0 then (0, 0)
  else if u % 7 = 1 ∨ u % 7 = 6 then (1, 0)
  else if u % 7 = 3 ∨ u % 7 = 4 then (-1, -1)
  else (0, 1)

/-- The cubic Nebentypus character `eps_7` of conductor `7` induced to modulus `189`. -/
noncomputable def eps7 (u : ℤ) : ℂ :=
  if Int.gcd u 189 = 1 then eisensteinToComplex (eps7Int u) else 0

/-- Exact `Z[omega]`-valued Hecke character `psi` of `E : y^2 = x^3 + varpi^2 / 4` at `p = 7`:
for `x` coprime to `3 * varpi`, normalizing `u * x = (A, B) = (1, 0) (mod 3)` for the unique unit
`u` in `Z[omega]^x`, `psi(x) = eps_7(A + 2 * B) * (A + B * omega)`. -/
def heckeChar7Int (x : ℤ × ℤ) : ℤ × ℤ :=
  if (x.1 + x.2) % 3 = 0 ∨ (x.1 + 2 * x.2) % 7 = 0 then (0, 0)
  else if x.1 % 3 = 1 ∧ x.2 % 3 = 0 then
    eisensteinMul (eps7Int (x.1 + 2 * x.2)) x
  else if (-x.1) % 3 = 1 ∧ (-x.2) % 3 = 0 then
    eisensteinMul (eps7Int (-x.1 - 2 * x.2)) (-x.1, -x.2)
  else if (-x.2) % 3 = 1 ∧ (x.1 - x.2) % 3 = 0 then
    eisensteinMul (eps7Int (2 * x.1 - 3 * x.2)) (-x.2, x.1 - x.2)
  else if x.2 % 3 = 1 ∧ (x.2 - x.1) % 3 = 0 then
    eisensteinMul (eps7Int (3 * x.2 - 2 * x.1)) (x.2, x.2 - x.1)
  else if (x.2 - x.1) % 3 = 1 ∧ (-x.1) % 3 = 0 then
    eisensteinMul (eps7Int (x.2 - 3 * x.1)) (x.2 - x.1, -x.1)
  else
    eisensteinMul (eps7Int (3 * x.1 - x.2)) (x.1 - x.2, x.1)

/-- Complex-valued Hecke character `psi` of `E : y^2 = x^3 + varpi^2 / 4` at
`varpi = 1 + 3 * omega`. -/
noncomputable def heckeChar7 (x : ℤ × ℤ) : ℂ :=
  eisensteinToComplex (heckeChar7Int x)

/-- Complex-valued Hecke character of `E' : y^2 = x^3 + conj(varpi)^2 / 4` at
`conj(varpi) = -2 - 3 * omega`. -/
noncomputable def heckeChar7Conj (x : ℤ × ℤ) : ℂ :=
  eisensteinToComplex (eisensteinConj (heckeChar7Int (eisensteinConj x)))

/-- Fourier coefficients `a_n` of the weight-`2` CM Hecke theta newform `f_psi` of level `189`. -/
noncomputable def heckeCoeff7 (n : ℕ) : ℂ :=
  if n = 0 then 0
  else
    (∑ x ∈ (Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun x => eisensteinNorm x = (n : ℤ)),
      heckeChar7 x) / 6

/-- Fourier coefficients `conj(a_n)` of the conjugate CM Hecke theta newform of level `189`. -/
noncomputable def heckeCoeff7Conj (n : ℕ) : ℂ :=
  starRingEnd ℂ (heckeCoeff7 n)

/-- The weight-`2` CM Hecke theta newform `f_psi in S_2^{new}(Gamma_0(189), eps_7)`. -/
noncomputable def heckeTheta7 (tau : ℂ) : ℂ :=
  ∑' n : ℕ, heckeCoeff7 n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau)

/-- The conjugate weight-`2` CM Hecke theta newform in `S_2^{new}(Gamma_0(189), conj(eps_7))`. -/
noncomputable def heckeTheta7Conj (tau : ℂ) : ℂ :=
  ∑' n : ℕ, heckeCoeff7Conj n * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * tau)

/-- Fundamental CM period `Omega = (1 + 2 * omega) * (2 * pi * i) * int_0^{i*infty} f_psi(tau) dtau`
(`= -i * sqrt(3) * L(f_psi, 1)`), normalizing all prime-to-`7` cusp periods of `f_psi` into
`Z[omega]`. -/
noncomputable def cmFundamentalPeriod : ℂ :=
  eisensteinToComplex (1, 2) * (2 * (Real.pi : ℂ) * Complex.I) *
    ∫ y in Set.Ioi (0 : ℝ), Complex.I * heckeTheta7 ((y : ℂ) * Complex.I)

/-- The `96`-entry base table of `3 * xi_tilde` on the Atkin--Lehner--twist quotient
`(P^1(Z / 27 Z) / C_3) x P^1(Z / 7 Z)` (`64` nonzero entries, all in a `12`-element subset of
`Z[omega]`). -/
def maninBase96 (idx : ℕ) : ℤ × ℤ :=
  match idx with
  | 3 | 12 | 21 | 33 | 50 | 59 | 61 | 76 | 94 => (-3, -3)
  | 5 | 14 | 22 | 25 | 34 | 36 | 43 | 52 | 74 | 83 => (-3, 0)
  | 16 | 24 | 64 => (-2, -1)
  | 7 | 15 | 23 | 39 | 79 | 95 => (-1, -2)
  | 11 | 30 | 42 | 46 | 68 | 69 | 90 => (0, -3)
  | 13 | 18 | 27 | 53 | 65 => (0, 3)
  | 32 | 40 | 48 => (1, -1)
  | 0 | 8 | 56 | 72 | 80 | 88 => (1, 2)
  | 31 | 47 | 55 | 63 | 71 | 87 => (2, 1)
  | 19 | 57 | 58 | 66 | 85 | 89 => (3, 0)
  | 35 | 44 | 84 => (3, 3)
  | _ => (0, 0)

/-- Exact `Z[omega]` value of `3 / Omega` times the `eps_7`-twisted Manin symbol `xi(c, d)` of
`f_psi` for any primitive pair `(c, d)` modulo `189`, assembling all `288` orbits via `C_3 x eps_7`
equivariance. -/
def maninSymbol189 (c d : ℤ) : ℤ × ℤ :=
  let p3 : ℕ × (ℤ × ℤ) :=
    if c % 3 ≠ 0 then
      let r27 := d * (c ^ 17 % 27) % 27
      let q := r27 / 9
      ((r27 % 9).toNat, if q % 3 = 0 then (1, 0) else if q % 3 = 1 then (0, 1) else (-1, -1))
    else
      let r9 := (c * (d ^ 17 % 27) % 27) / 3
      let q := -(r9 / 3)
      (9 + (r9 % 3).toNat, if q % 3 = 0 then (1, 0) else if q % 3 = 1 then (0, 1) else (-1, -1))
  let p7 : ℕ × (ℤ × ℤ) :=
    if c % 7 ≠ 0 then
      ((d * (c ^ 5 % 7) % 7).toNat, eps7Int c)
    else
      (7, eps7Int d)
  eisensteinMul (eisensteinMul p3.2 p7.2) (maninBase96 (p3.1 * 8 + p7.1))

/-- Minimal positive-denominator counterexample `[[190, 51], [7749, 2080]]` in `Gamma_1(189)`
(`gamma * 0 = 51 / 2080`). -/
def gammaMinPos : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 190 51 7749 2080

/-- Conjugate counterexample `[[190, -51], [-7749, 2080]]` in `Gamma_1(189)` refuting oldform
period vanishing for the second split factor `conj(varpi) = -2 - 3 * omega` of `p = 7`. -/
def gammaMinNeg : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 190 (-51) (-7749) 2080

/-- Absolute minimal-`|d|` counterexample `[[11152, 121], [-156681, -1700]]` in `Gamma_1(189)`
(`gamma * 0 = -121 / 1700`). -/
def gammaMinAbs : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 11152 121 (-156681) (-1700)

/-- The `12` exact nonzero Eisenstein values `P_{f_psi}(7^j * 51 / 2080) / Omega`
(`0 <= j < 12`). -/
def orbitPos12 (j : ℕ) : ℤ × ℤ :=
  match j % 12 with
  | 0 => (-1, 0)
  | 1 => (-1, -2)
  | 2 => (0, -1)
  | 3 => (0, -1)
  | 4 => (-1, -1)
  | 5 => (-2, 0)
  | 6 => (-1, -1)
  | 7 => (-1, -2)
  | 8 => (0, -1)
  | 9 => (-1, -2)
  | 10 => (1, -1)
  | _ => (1, 0)

/-- The `16` exact nonzero Eisenstein values `P_{f_psi}(-7^j * 121 / 1700) / Omega`
(`0 <= j < 16`). -/
def orbitAbs16 (j : ℕ) : ℤ × ℤ :=
  match j % 16 with
  | 0 => (-1, -1)
  | 1 => (-1, -2)
  | 2 => (0, -1)
  | 3 => (-1, -1)
  | 4 => (0, -1)
  | 5 => (-1, -1)
  | 6 => (-2, -1)
  | 7 => (-1, -1)
  | 8 => (-2, -1)
  | 9 => (-1, -2)
  | 10 => (1, -1)
  | 11 => (0, -1)
  | 12 => (1, -1)
  | 13 => (0, -1)
  | 14 => (-1, -1)
  | _ => (0, -1)

/-- Principal (trivial) Dirichlet character modulo `N`. -/
def trivialCharMod (N : ℕ) (a : ℤ) : ℂ :=
  if Int.gcd a (N : ℤ) = 1 then 1 else 0

/-- Dedekind eta function `eta(tau) = exp(pi * i * tau / 12) * prod_{n >= 1} (1 - q^n)` on `H`. -/
noncomputable def dedekindEta (tau : ℂ) : ℂ :=
  Complex.exp ((Real.pi : ℂ) * Complex.I * tau / 12) *
    ∏' n : ℕ, (1 - Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n + 1 : ℕ) : ℂ) * tau))

/-- The weight-`2` newform `f_11(tau) = eta(tau)^2 * eta(11 * tau)^2` in
`S_2^{new}(Gamma_0(11))`. -/
noncomputable def newform11 (tau : ℂ) : ℂ :=
  dedekindEta tau ^ 2 * dedekindEta (11 * tau) ^ 2

/-- Coefficient of `q^k` in `prod_{m >= 1} (1 - q^m)^2` via Euler's pentagonal number theorem. -/
def etaSqCoeff (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 * k + 1),
    ∑ j ∈ Finset.range (2 * k + 1),
      let a : ℤ := (i : ℤ) - (k : ℤ)
      let b : ℤ := (j : ℤ) - (k : ℤ)
      if a * (3 * a - 1) + b * (3 * b - 1) = 2 * (k : ℤ) then (-1 : ℤ) ^ (a + b).natAbs else 0

/-- Exact integer Fourier coefficients of `f_11(tau) = sum_{n >= 1} c_n * q^n`. -/
def newform11Coeff (n : ℕ) : ℤ :=
  if n = 0 then 0
  else ∑ j ∈ Finset.range ((n - 1) / 11 + 1), etaSqCoeff (n - 1 - 11 * j) * etaSqCoeff j

/-- Real plus-period `Omega_11^+ = 5 * L(f_11, 1) = 10 * pi * int_0^infty Re(f_11(i * y)) dy > 0`
of `X_0(11)`. -/
noncomputable def omega11Plus : ℝ :=
  10 * Real.pi * ∫ y in Set.Ioi (0 : ℝ), (newform11 ((y : ℂ) * Complex.I)).re

/-- Real minus-period `Omega_11^- = Im(P_{f_11}(1 / 3)) > 0` of `X_0(11)`. -/
noncomputable def omega11Minus : ℝ :=
  (normalizedPeriod newform11 (1 / 3)).im

/-- Counterexample matrix `gamma_11 = [[23, 5], [55, 12]]` in `Gamma_1(11)` (`gamma_11 * 0 = 5/12`)
for the general weight-`2` newform `f_11`. -/
def gamma11 : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2 23 5 55 12

/-- Both `varpi = 1 + 3 * omega` and `conj(varpi) = -2 - 3 * omega` are split prime factors of
`p = 7` in `K = Q(sqrt(-3))`. -/
theorem split_prime_seven_factors :
    IsSplitPrimeFactor 7 varpi7 ∧ IsSplitPrimeFactor 7 varpi7Conj := by
  sorry

/-- Both `eps_7` and `conj(eps_7)` are cubic Dirichlet characters modulo `189`. -/
theorem eps7_cubic_dirichlet_char :
    IsCubicDirichletChar 189 eps7 ∧
      IsCubicDirichletChar 189 (fun u : ℤ => starRingEnd ℂ (eps7 u)) := by
  sorry

/-- The character `heckeChar7` is the algebraic Hecke character of exact conductor
`(3 * varpi) = (3 + 9 * omega)` associated to `E : y^2 = x^3 + varpi^2 / 4` at
`varpi = 1 + 3 * omega`. -/
theorem heckeChar7_cm_curve_character :
    IsCMCurveHeckeCharacter varpi7 conductor7 heckeChar7 := by
  sorry

/-- On the global integral model `y^2 + varpi * y = x^3`, the Frobenius trace identity
`#E(O_K / (pi)) = N(pi) + 1 - (psi(pi) + conj(psi(pi)))` holds at every good prime ideal `pi` not
dividing `3 * varpi` (including the inert prime `(2)` over `F_4`, where `#E(F_4) = 3`). -/
theorem heckeChar7_minimal_model_all_good_primes :
    ∀ pi : ℤ × ℤ, IsEisensteinPrime pi →
      ¬ EisensteinDvd pi conductor7 →
      ((cmCurveMinimalAffineCount varpi7 pi : ℤ) : ℂ) =
        (eisensteinNorm pi : ℂ) - (heckeChar7 pi + starRingEnd ℂ (heckeChar7 pi)) := by
  sorry

/-- The conjugate character `heckeChar7Conj` is the algebraic Hecke character of exact conductor
`(3 * conj(varpi)) = (-6 - 9 * omega)` associated to `E' : y^2 = x^3 + conj(varpi)^2 / 4`. -/
theorem heckeChar7Conj_cm_curve_character :
    IsCMCurveHeckeCharacter varpi7Conj conductor7Conj heckeChar7Conj := by
  sorry

/-- Exact initial values and Hecke multiplicativity of the theta coefficients `heckeCoeff7` and
`heckeCoeff7Conj`. -/
theorem heckeCoeff7_multiplicative :
    IsHeckeThetaCoeffs heckeChar7 heckeCoeff7 ∧
      IsHeckeThetaCoeffs heckeChar7Conj heckeCoeff7Conj ∧
      heckeCoeff7 0 = 0 ∧
      heckeCoeff7 1 = 1 ∧
      heckeCoeff7 2 = 0 ∧
      heckeCoeff7 7 = eisensteinToComplex (-2, -3) ∧
      (∀ n : ℕ, n % 3 ≠ 1 → heckeCoeff7 n = 0) ∧
      (∀ m n : ℕ, Nat.Coprime m n → heckeCoeff7 (m * n) = heckeCoeff7 m * heckeCoeff7 n) ∧
      ∀ q k : ℕ, Nat.Prime q →
        heckeCoeff7 (q ^ (k + 2)) =
          heckeCoeff7 q * heckeCoeff7 (q ^ (k + 1)) -
            eps7 (q : ℤ) * (q : ℂ) * heckeCoeff7 (q ^ k) := by
  sorry

/-- The Hecke theta series `heckeTheta7` is a weight-`2` newform of exact minimal level `189` and
cubic Nebentypus `eps_7` on `Gamma_0(189)`. -/
theorem heckeTheta7_newform :
    IsWeightTwoNewform 189 eps7 heckeTheta7 heckeCoeff7 := by
  sorry

/-- The conjugate Hecke theta series `heckeTheta7Conj` is a weight-`2` newform of exact minimal
level `189` and cubic Nebentypus `conj(eps_7)` on `Gamma_0(189)`. -/
theorem heckeTheta7Conj_newform :
    IsWeightTwoNewform 189 (fun u : ℤ => starRingEnd ℂ (eps7 u))
      heckeTheta7Conj heckeCoeff7Conj := by
  sorry

/-- Cubic translation eigenrelation `f_psi(tau + 1 / 3) = omega * f_psi(tau)` and its
Atkin--Lehner-conjugate `Gamma_0(63)` slash symmetry
`(f_psi |_2 [[1, 0], [63, 1]])(tau) = omega^2 * f_psi(tau)`. -/
theorem heckeTheta7_shift_and_gamma0_63 :
    (∀ tau ∈ UpperHalfPlaneSet,
      heckeTheta7 (tau + (1 : ℂ) / 3) = omegaComplex * heckeTheta7 tau) ∧
    ∀ tau ∈ UpperHalfPlaneSet,
      slashTwo heckeTheta7 (mat2 1 0 63 1) tau = omegaComplex ^ 2 * heckeTheta7 tau := by
  sorry

/-- Nonvanishing of the fundamental CM period `Omega = cmFundamentalPeriod` (equivalently
`L(f_psi, 1) != 0`), established quantitatively via the Atkin--Lehner involution `W_189` at
`y_0 = 1 / sqrt(189)`. -/
theorem cmFundamentalPeriod_ne_zero :
    cmFundamentalPeriod ≠ 0 := by
  sorry

/-- Unconditional Lebesgue integrability, horizontal contour-limit equivalence
`lim_{eps -> 0^+} int_0^r f(p^k * (x + i * eps)) dx = oldformCuspPeriod f p k r`, and `p^k`-scaling
to `normalizedPeriod f (r * p^k)` for every weight-`2` cusp form `f`. -/
theorem oldformCuspPeriod_integrable_and_horizontal_limit
    {N : ℕ} {chi : ℤ → ℂ} {f : ℂ → ℂ} (hf : IsWeightTwoCuspForm N chi f)
    (p : ℕ) (hp : 0 < p) (k : ℤ) (r : ℚ) :
    MeasureTheory.IntegrableOn
      (fun y : ℝ =>
        Complex.I *
          (f ((((p : ℝ) ^ k * y : ℝ) : ℂ) * Complex.I) -
            f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((r : ℂ) + (y : ℂ) * Complex.I))))
      (Set.Ioi (0 : ℝ)) ∧
    Filter.Tendsto
      (fun eps : ℝ =>
        ∫ x in (0 : ℝ)..(r : ℝ),
          f ((((p : ℝ) ^ k : ℝ) : ℂ) * ((x : ℂ) + (eps : ℂ) * Complex.I)))
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds (oldformCuspPeriod f p k r)) ∧
    2 * (Real.pi : ℂ) * Complex.I * ((((p : ℝ) ^ k : ℝ) : ℂ) * oldformCuspPeriod f p k r) =
      normalizedPeriod f (r * (p : ℚ) ^ k) := by
  sorry

/-- Universal positive vanishing law: for any weight-`2` cusp form `f in S_2(Gamma_0(N), chi)`
(`N >= 2`), any prime `p`, and any `gamma = [[a, b], [c, d]] in Gamma_1(N)`, if `b = p^e * b_0`
with `p^j * b_0 = 1 (mod d)` for some `j : N`, then `int_0^{gamma 0} f(p^(j - e) * tau) dtau = 0`.
In particular, vanishing holds automatically whenever `p` is a primitive root modulo `|d|`. -/
theorem oldformCuspPeriod_vanishes_of_power_congruent_one
    {N : ℕ} {chi : ℤ → ℂ} {f : ℂ → ℂ} (hN : 2 ≤ N) (hf : IsWeightTwoCuspForm N chi f)
    (p : ℕ) (hp : Nat.Prime p) (gamma : Matrix (Fin 2) (Fin 2) ℤ) (hg : InGamma1 N gamma)
    (e j : ℕ) (b0 : ℤ) (hb : gamma 0 1 = (p : ℤ) ^ e * b0)
    (hcong : gamma 1 1 ∣ ((p : ℤ) ^ j * b0 - 1)) :
    oldformCuspPeriod f p ((j : ℤ) - (e : ℤ)) (cuspRational gamma) = 0 := by
  sorry

/-- Exact evaluation of every `eps_7`-twisted Manin symbol of `heckeTheta7` on `SL_2(Z)` in terms
of `maninSymbol189` and `cmFundamentalPeriod`, together with the universal `3`-adic Eisenstein
coboundary `maninSymbol189 c d = (-1 - 2 * omega) * (1_{7 | c} - 1_{7 | d}) (mod 3)`. -/
theorem heckeTheta7_modular_symbol_and_coboundary :
    (∀ g : Matrix (Fin 2) (Fin 2) ℤ, IsSL2Z g → g 1 0 ≠ 0 → g 1 1 ≠ 0 →
      (3 : ℂ) *
          (normalizedPeriod heckeTheta7 ((g 0 0 : ℚ) / (g 1 0 : ℚ)) -
            normalizedPeriod heckeTheta7 ((g 0 1 : ℚ) / (g 1 1 : ℚ))) =
        eisensteinToComplex (maninSymbol189 (g 1 0) (g 1 1)) * cmFundamentalPeriod) ∧
    ((3 : ℂ) *
        (2 * (Real.pi : ℂ) * Complex.I *
          ∫ y in Set.Ioi (0 : ℝ), Complex.I * heckeTheta7 ((y : ℂ) * Complex.I)) =
      eisensteinToComplex (maninSymbol189 0 1) * cmFundamentalPeriod) ∧
    ∀ c d : ℤ, Int.gcd (Int.gcd c d) 189 = 1 →
      EisensteinDvd (3, 0)
        (eisensteinSub (maninSymbol189 c d)
          (eisensteinMul
            ((if (7 : ℤ) ∣ c then (1 : ℤ) else 0) - (if (7 : ℤ) ∣ d then (1 : ℤ) else 0), 0)
            (-1, -2))) := by
  sorry

/-- Exact `Z[omega]`-integrality of `P_{f_psi}(r) / Omega` when `7` does not divide `den(r)`, and
universal `3`-adic nonvanishing `P_{f_psi}(r) / Omega in (-1 - 2 * omega) / 3 + Z[omega]` when
`7` divides `den(r)`. -/
theorem heckeTheta7_rational_period_dichotomy (r : ℚ) :
    (¬ 7 ∣ r.den →
      ∃ z : ℤ × ℤ,
        normalizedPeriod heckeTheta7 r = eisensteinToComplex z * cmFundamentalPeriod) ∧
    (7 ∣ r.den →
      (∃ z : ℤ × ℤ,
        (3 : ℂ) * normalizedPeriod heckeTheta7 r =
          eisensteinToComplex (eisensteinAdd (-1, -2) (eisensteinMul (3, 0) z)) *
            cmFundamentalPeriod) ∧
      normalizedPeriod heckeTheta7 r ≠ 0) := by
  sorry

/-- Universal negative-exponent obstruction (`k < -v_7(b)`) and exact finite-orbit criterion for
vanishing of `int_0^{gamma 0} f_psi(7^k * tau) dtau` over all `gamma in Gamma_1(189)` with
`b != 0`. -/
theorem heckeTheta7_oldform_zero_period_iff
    (gamma : Matrix (Fin 2) (Fin 2) ℤ) (hg : InGamma1 189 gamma) (hb : gamma 0 1 ≠ 0) :
    (∀ k : ℤ, k < -(((gamma 0 1).natAbs.factorization 7 : ℕ) : ℤ) →
      oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) ≠ 0) ∧
    ((∃ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) = 0) ↔
      ∃ j : ℕ, j < (gamma 1 1).natAbs ∧
        oldformCuspPeriod heckeTheta7 7
          ((j : ℤ) - (((gamma 0 1).natAbs.factorization 7 : ℕ) : ℤ))
          (cuspRational gamma) = 0) := by
  sorry

/-- Exact `12`-periodic orbit evaluation and unconditional nonvanishing for every `k in Z` at the
minimal positive-denominator counterexample `gammaMinPos = [[190, 51], [7749, 2080]]` in
`Gamma_1(189)`. -/
theorem heckeTheta7_gammaMinPos_all_nonzero :
    InGamma1 189 gammaMinPos ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod heckeTheta7 (cuspRational gammaMinPos * (7 : ℚ) ^ k) =
          eisensteinToComplex (orbitPos12 k.toNat) * cmFundamentalPeriod) ∧
      ∀ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gammaMinPos) ≠ 0 := by
  sorry

/-- Infinite family `T^m * gammaMinPos` (`m in Z`) of matrices in `Gamma_1(189)` with pairwise
distinct rational cusps `m + 51 / 2080` and nonvanishing oldform periods for all `k in Z`. -/
theorem heckeTheta7_infinite_counterexample_family :
    Function.Injective
      (fun m : ℤ => cuspRational (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080)) ∧
    ∀ m : ℤ,
      InGamma1 189 (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080) ∧
      ∀ k : ℤ,
        oldformCuspPeriod heckeTheta7 7 k
          (cuspRational (mat2 (190 + 7749 * m) (51 + 2080 * m) 7749 2080)) ≠ 0 := by
  sorry

/-- Unconditional nonvanishing across all `k in Z` for the second split factor
`conj(varpi) = -2 - 3 * omega` of `p = 7` at `gammaMinNeg = [[190, -51], [-7749, 2080]]` in
`Gamma_1(189)`. -/
theorem heckeTheta7Conj_gammaMinNeg_all_nonzero :
    InGamma1 189 gammaMinNeg ∧
      ∀ k : ℤ, oldformCuspPeriod heckeTheta7Conj 7 k (cuspRational gammaMinNeg) ≠ 0 := by
  sorry

/-- Absolute minimal-`|d|` counterexample `gammaMinAbs = [[11152, 121], [-156681, -1700]]` in
`Gamma_1(189)` (with exact `16`-periodic orbit values) and sharp optimality: for every
`gamma in Gamma_1(189)` with `|d| < 1700` or `0 < d < 2080`, there exists `k in Z` with
`int_0^{gamma 0} f_psi(7^k * tau) dtau = 0`. -/
theorem heckeTheta7_gammaMinAbs_and_sharp_optimality :
    InGamma1 189 gammaMinAbs ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod heckeTheta7 (cuspRational gammaMinAbs * (7 : ℚ) ^ k) =
          eisensteinToComplex (orbitAbs16 k.toNat) * cmFundamentalPeriod) ∧
      (∀ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gammaMinAbs) ≠ 0) ∧
      ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ, InGamma1 189 gamma →
        (|gamma 1 1| < 1700 ∨ (0 < gamma 1 1 ∧ gamma 1 1 < 2080)) →
        ∃ k : ℤ, oldformCuspPeriod heckeTheta7 7 k (cuspRational gamma) = 0 := by
  sorry

/-- The eta product `f_11(tau) = eta(tau)^2 * eta(11 * tau)^2` is a weight-`2` newform of exact
minimal level `11` with trivial Nebentypus modulo `11`, and both fundamental periods
`Omega_11^+ = 5 * L(f_11, 1)` and `Omega_11^- = Im(P_{f_11}(1 / 3))` are strictly positive. -/
theorem newform11_is_weight_two_newform :
    IsWeightTwoNewform 11 (trivialCharMod 11) newform11 (fun n : ℕ => (newform11Coeff n : ℂ)) ∧
      0 < omega11Plus ∧
      0 < omega11Minus := by
  sorry

/-- Refutation of the general weight-`2` newform question at level `N = p = 11` and
`gamma_11 = [[23, 5], [55, 12]]` in `Gamma_1(11)`: across all `k in Z`, the normalized oldform
period `P_{f_11}(11^k * 5 / 12)` takes only the three nonzero values
`-(5 / 2) * Omega_11^+ +- i * Omega_11^-` (`k >= 0`) and `(13 / 10) * Omega_11^+ + i * Omega_11^-`
(`k < 0`), so `int_0^{gamma_11 0} f_11(11^k * tau) dtau != 0` for every `k in Z`. -/
theorem newform11_gamma11_exact_periods_and_disproof :
    InGamma1 11 gamma11 ∧
      (∀ k : ℤ, 0 ≤ k →
        normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
          (-(5 : ℂ) / 2) * (omega11Plus : ℂ) +
            (-1 : ℂ) ^ k.toNat * Complex.I * (omega11Minus : ℂ)) ∧
      (∀ k : ℤ, k < 0 →
        normalizedPeriod newform11 (cuspRational gamma11 * (11 : ℚ) ^ k) =
          ((13 : ℂ) / 10) * (omega11Plus : ℂ) + Complex.I * (omega11Minus : ℂ)) ∧
      ∀ k : ℤ, oldformCuspPeriod newform11 11 k (cuspRational gamma11) ≠ 0 := by
  sorry

/-- Main theorem (negative answer to MathOverflow Question 495980): there exist a rational prime
`p` splitting in `K = Q(sqrt(-3))` with prime factor `varpi`, the algebraic Hecke character `psi`
of `E : y^2 = x^3 + varpi^2 / 4`, its weight-`2` Hecke theta newform `f` of level `N >= 2` with
cubic Nebentypus on `Gamma_0(N)`, and `gamma in Gamma_1(N)` such that
`int_0^{gamma 0} f(p^k * tau) dtau != 0` for every integer `k`. -/
theorem mathoverflow_495980_disproof :
    ¬ ∀ (p N : ℕ) (varpi fcond : ℤ × ℤ) (psi : ℤ × ℤ → ℂ)
        (chi : ℤ → ℂ) (f : ℂ → ℂ) (a : ℕ → ℂ),
        2 ≤ N →
        IsSplitPrimeFactor p varpi →
        IsCMCurveHeckeCharacter varpi fcond psi →
        IsHeckeThetaCoeffs psi a →
        IsCubicDirichletChar N chi →
        IsWeightTwoNewform N chi f a →
        ∀ gamma : Matrix (Fin 2) (Fin 2) ℤ,
          InGamma1 N gamma →
          ∃ k : ℤ, oldformCuspPeriod f p k (cuspRational gamma) = 0 := by
  sorry

end Mathoverflow495980

end

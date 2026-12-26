module

public import OSR.Toolkit.MonomialTower
public import OSR.Toolkit.RootSubstitution
public import OSR.Toolkit.RootsOfMonomials
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# The substitution of a root of `(c x^q)^n`, and of `x^(1/k)`

RUBI writes `∫ (a + b (c x^q)^n)^p dx` with `y = ((c x^q)^n/c^n)^(1/(n q))`, a constant times `x`, or for a fraction `n` with
`y = x^(1/k)`, `k = Denominator[n]`.

* `MonomialPowerHasRootAt`: what the first `y` needs at a point; `monomialPowerHasRootAt_real`, `monomialPowerHasRootAt_real_of_conditions`
  and `monomialPowerHasRootAt_complex` say when it has that;
* `InterpretationLaws.scaled_binomial_power_substitution` and `InterpretationLaws.scaled_monomial_times_binomial_power_substitution`: the rule,
  the second with a factor `(d x)^m`;
* `InterpretationLaws.root_through_denominator_substitution` and `InterpretationLaws.root_through_denominator_substitution_with_factor`: the rule with `y = x^(1/k)`, for an integrand
  that may leave points out;
* `exists_pos_of_binomial_of_monomial_power` and `exists_sign_of_pow_pos`: over ℝ the cut `x > 0` leaves a point.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `((c x^q)^n/c^n)^(1/(n q))`. -/
def rootOfMonomialPower : Expr :=
  .pow (.app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")) (.pow (.pow (.var "c") (.var "n")) (.int (-1))))
    (.pow (.app2 .mul (.var "n") (.var "q")) (.int (-1)))

/-- `(a + b c^n y^(n q))^p` with `x` for `y`. -/
def scaledBinomialOfRoot : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n"))) (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")

/-- What `y = (u)^(1/(n q))`, `u = (c x^q)^n/c^n`, needs at `x = v` to be a new variable with `c^n y^(n q) = (c x^q)^n`. -/
structure MonomialPowerHasRootAt (P : PowerExtension I) (env : String → 𝕜) (v : 𝕜) : Prop where
  coeff : P.powDefined (env "c") (env "n")
  root : P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹
  pow_defined : P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "n" * env "q")
  pow_eq : P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "n" * env "q") =
    P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹

/-- `y' = y/x` for the root `y` of `(c x^q)^n/c^n`. -/
theorem InterpretationLaws.hasStrictDerivAt_root_of_monomial_power (L : InterpretationLaws I P) {c n q v : 𝕜} (nq0 : n * q ≠ 0) (h1 : P.powDefined v q)
    (h2 : P.powDefined (c * P.pow v q) n) (h3 : P.powDefined c n) (h4 : P.powDefined (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹) :
    HasStrictDerivAt (fun w => P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹)
      (P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹) v := by
  have u0 := L.pow.ne_zero _ _ h2
  have v0 := L.pow.ne_zero _ _ h1
  have hx := hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1
  refine (hasStrictDerivAt_powerExtension_comp L.pow ((hasStrictDerivAt_powerExtension_comp L.pow (hx.const_mul c) h2).mul_const (P.pow c n)⁻¹) h4).congr_deriv ?_
  have c0 := left_ne_zero_of_mul u0
  have V0 := right_ne_zero_of_mul u0
  have C0 := L.alg.ne_zero _ _ h3
  have X0 := L.alg.ne_zero _ _ h2
  have n0 := left_ne_zero_of_mul nq0
  have q0 := right_ne_zero_of_mul nq0
  simp only [id]
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y
  generalize P.pow (c * P.pow v q) n = X at X0 ⊢
  generalize P.pow v q = V at V0 ⊢
  generalize P.pow c n = K at C0 ⊢
  field_simp

/-- **`∫ (a + b (c x^q)^n)^p dx = (x/y) ∫ (a + b c^n y^(n q))^p dy`** with `y = ((c x^q)^n/c^n)^(1/(n q))`, wherever `y` is a root in the sense of `MonomialPowerHasRootAt`. -/
theorem InterpretationLaws.scaled_binomial_power_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ binomialOfMonomialPower ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ binomialOfMonomialPower)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" * env "q" ≠ 0 ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → MonomialPowerHasRootAt P env v) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul (.app2 .mul (.var "x") (.pow rootOfMonomialPower (.int (-1)))) (.var "I1"))
      [("I1", scaledBinomialOfRoot)] [("I1", rootOfMonomialPower)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, by decide⟩ hF' hv fun env hc t hF => ?_
  obtain ⟨nq0, hs⟩ := hs env hc
  simp only [binomialOfMonomialPower, scaledBinomialOfRoot, rootOfMonomialPower] at hF ⊢
  read_rule at hF ⊢
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (P.pow (P.pow (env "c" * P.pow w (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨⟨h1, h2⟩, _⟩, hq⟩
    obtain ⟨h3, h4, -, -⟩ := hs v hq h1 h2
    have hd := L.hasStrictDerivAt_root_of_monomial_power nq0 h1 h2 h3 h4
    have Y0 := L.alg.ne_zero _ _ h4
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (P.pow (P.pow (env "c" * P.pow t (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹)⁻¹,
    fun v => P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨⟨h1, h2⟩, h4⟩, hq⟩ hC
  obtain ⟨h3, h5, h6, h7⟩ := hs v hq h1 h2
  have hd := L.hasStrictDerivAt_root_of_monomial_power nq0 h1 h2 h3 h5
  have Y0 := L.alg.ne_zero _ _ h5
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : env "b" * P.pow (env "c") (env "n") * (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) =
      env "b" * P.pow (env "c" * P.pow v (env "q")) (env "n") := by
    generalize P.pow (env "c" * P.pow v (env "q")) (env "n") = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, Y0⟩, rfl⟩, ⟨⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ = Y at Y0 ⊢
  field_simp

/-- Over ℂ, off the cut of `(c x^q)^n/c^n`: `n q` is an integer, or `1/(n q)` is a real number from -1 to 1. -/
theorem monomialPowerHasRootAt_complex {E : HeadInterpretation ℂ} {env : String → ℂ} {v : ℂ} (hc : (PowerExtension.complexWithHeads E).powDefined (env "c") (env "n"))
    (nq0 : env "n" * env "q" ≠ 0) (hu : (env "c" * v ^ env "q") ^ env "n" * (env "c" ^ env "n")⁻¹ ∈ Complex.slitPlane)
    (hn : (∃ k : ℤ, env "n" * env "q" = k) ∨ ∃ r : ℝ, (env "n" * env "q")⁻¹ = r ∧ |r| ≤ 1) :
    MonomialPowerHasRootAt (PowerExtension.complexWithHeads E) env v := by
  have L := InterpretationLaws.complexWithHeads E
  have h4 : (PowerExtension.complexWithHeads E).powDefined ((PowerExtension.complexWithHeads E).pow (env "c" * (PowerExtension.complexWithHeads E).pow v (env "q")) (env "n") *
    ((PowerExtension.complexWithHeads E).pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ := .inl hu
  have h1 : ∀ u : ℂ, (PowerExtension.complexWithHeads E).pow u 1 = u := Complex.cpow_one
  rcases hn with ⟨k, hk⟩ | ⟨r, hr, r1⟩
  · refine ⟨hc, h4, ?_, ?_⟩
    · rw [hk] at h4 ⊢; exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h4)
    · have h5 := (L.alg.mul_int _ _ k h4).2
      rw [hk] at nq0 h5 ⊢
      rw [L.pow.pow_int, ← h5, inv_mul_cancel₀ nq0, h1]
  · have h5 := PowersOfPowerMultiplyAt.complexWithHeads E (PowersOfPowerMultiplyAt.complex hu r1) (env "n" * env "q")
    rw [← hr] at h5
    exact ⟨hc, h4, h5.1, h5.2.trans (by rw [inv_mul_cancel₀ nq0]; exact h1 _)⟩

/-- The same rule with a factor `(d x)^m`: `d y` needs a power with exponent `m`, too. -/
theorem InterpretationLaws.scaled_monomial_times_binomial_power_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower) ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower))
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → env "n" * env "q" ≠ 0 ∧ ∀ v, Q (Function.update env "x" v) →
      P.powDefined (env "d" * v) (env "m") → P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") → MonomialPowerHasRootAt P env v ∧
        P.powDefined (env "d" * P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "m")) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")))
        (.pow (.app2 .mul rootOfMonomialPower (.pow (.app2 .mul (.var "d") rootOfMonomialPower) (.var "m"))) (.int (-1)))) (.var "I1"))
      [("I1", .app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) scaledBinomialOfRoot)] [("I1", rootOfMonomialPower)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, by decide⟩ hF' hv fun env hc t hF => ?_
  obtain ⟨nq0, hs⟩ := hs env hc
  simp only [binomialOfMonomialPower, scaledBinomialOfRoot, rootOfMonomialPower] at hF ⊢
  read_rule at hF ⊢
  have hs : ∀ v, Q (Function.update env "x" v) → P.powDefined (env "d" * v) (env "m") → P.powDefined v (env "q") → P.powDefined (env "c" * P.pow v (env "q")) (env "n") →
      (P.powDefined (env "c") (env "n") ∧ P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹ ∧
      P.powDefined (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "n" * env "q") ∧
      P.pow (P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "n" * env "q") =
        P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) ∧
      P.powDefined (env "d" * P.pow (P.pow (env "c" * P.pow v (env "q")) (env "n") * (P.pow (env "c") (env "n"))⁻¹) (env "n" * env "q")⁻¹) (env "m") :=
    fun v hq h0 h1 h2 => ⟨⟨(hs v hq h0 h1 h2).1.1, (hs v hq h0 h1 h2).1.2, (hs v hq h0 h1 h2).1.3, (hs v hq h0 h1 h2).1.4⟩, (hs v hq h0 h1 h2).2⟩
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "d" = d, env "m" = m at hF hs nq0 ⊢
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * P.pow (d * w) m * (P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹ *
      P.pow (d * P.pow (P.pow (c * P.pow w q) n * (P.pow c n)⁻¹) (n * q)⁻¹) m)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h0, ⟨h1, h2⟩, _⟩, hq⟩
    obtain ⟨⟨h3, h5, -, -⟩, h8⟩ := hs v hq h0 h1 h2
    have hd := L.hasStrictDerivAt_root_of_monomial_power nq0 h1 h2 h3 h5
    have Y0 := L.alg.ne_zero _ _ h5
    have v0 := L.pow.ne_zero _ _ h1
    have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h0)
    have Z0 := L.alg.ne_zero _ _ h8
    have k1 := ((hasStrictDerivAt_id v).fun_mul (hasStrictDerivAt_powerExtension_comp L.pow ((hasStrictDerivAt_id v).const_mul d) h0)).hasDerivAt
    have k2 := (hd.fun_mul (hasStrictDerivAt_powerExtension_comp L.pow (hd.const_mul d) h8)).hasDerivAt.inv (mul_ne_zero Y0 Z0)
    refine (k1.mul k2).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    generalize P.pow (d * P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹) m = Z at Z0 ⊢
    generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
    generalize P.pow (d * v) m = X
    field_simp
    ring
  refine ⟨t * P.pow (d * t) m * (P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹ *
      P.pow (d * P.pow (P.pow (c * P.pow t q) n * (P.pow c n)⁻¹) (n * q)⁻¹) m)⁻¹, fun v => P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h0, ⟨h1, h2⟩, h4⟩, hq⟩ hC
  obtain ⟨⟨h3, h5, h6, h7⟩, h8⟩ := hs v hq h0 h1 h2
  have hd := L.hasStrictDerivAt_root_of_monomial_power nq0 h1 h2 h3 h5
  have Y0 := L.alg.ne_zero _ _ h5
  have Z0 := L.alg.ne_zero _ _ h8
  have v0 := L.pow.ne_zero _ _ h1
  have C0 := L.alg.ne_zero _ _ h3
  have e1 : b * P.pow c n * (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) = b * P.pow (c * P.pow v q) n := by
    generalize P.pow (c * P.pow v q) n = X
    field_simp
  rw [← hC, h7, e1]
  refine ⟨⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩,
    ⟨⟨h0, ⟨⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, ⟨⟨⟨h1, h2⟩, h3, C0⟩, nq0, .inr h5⟩, h8⟩, mul_ne_zero Y0 Z0⟩, rfl⟩,
    ⟨h8, ⟨h3, .inr h6⟩, h4⟩, ?_⟩
  generalize P.pow (d * P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹) m = Z at Z0 ⊢
  generalize P.pow (P.pow (c * P.pow v q) n * (P.pow c n)⁻¹) (n * q)⁻¹ = Y at Y0 ⊢
  field_simp

/-- `n q` and `1/(n q)` are integers. -/
theorem InterpretationLaws.monomialPowerHasRootAt_of_integers (L : InterpretationLaws I P) {env : String → 𝕜} {v : 𝕜} {k l : ℤ} (h2 : P.powDefined (env "c" * P.pow v (env "q")) (env "n"))
    (h3 : P.powDefined (env "c") (env "n")) (nq0 : env "n" * env "q" ≠ 0) (hk : env "n" * env "q" = k) (hl : (env "n" * env "q")⁻¹ = l) : MonomialPowerHasRootAt P env v := by
  have u0 := mul_ne_zero (L.alg.ne_zero _ _ h2) (inv_ne_zero (L.alg.ne_zero _ _ h3))
  have e : l * k = 1 := by
    have : ((l * k : ℤ) : 𝕜) = 1 := by push_cast; rw [← hk, ← hl, inv_mul_cancel₀ nq0]
    exact_mod_cast this
  refine ⟨h3, ?_, ?_, ?_⟩
  · rw [hl]; exact L.pow.int_defined _ _ u0
  · rw [hl, hk, L.pow.pow_int]; exact L.pow.int_defined _ _ (zpow_ne_zero _ u0)
  · rw [hl, hk, L.pow.pow_int, L.pow.pow_int, ← zpow_mul, e, zpow_one]

section Real

variable {E : HeadInterpretation ℝ} {env : String → ℝ} {v : ℝ}

/-- Over ℝ the root is right where `(c x^q)^n/c^n` is positive. -/
theorem monomialPowerHasRootAt_real (hc : (PowerExtension.realWithHeads E).powDefined (env "c") (env "n")) (nq0 : env "n" * env "q" ≠ 0)
    (hu : 0 < (env "c" * v ^ env "q") ^ env "n" * (env "c" ^ env "n")⁻¹) : MonomialPowerHasRootAt (PowerExtension.realWithHeads E) env v := by
  refine ⟨hc, .inl hu, .inl (Real.rpow_pos_of_pos hu _), ?_⟩
  change (((env "c" * v ^ env "q") ^ env "n" * (env "c" ^ env "n")⁻¹) ^ (env "n" * env "q")⁻¹) ^ (env "n" * env "q") = (env "c" * v ^ env "q") ^ env "n" * (env "c" ^ env "n")⁻¹
  rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ nq0, Real.rpow_one]

/-- `(c w)^n = c^n w^n` for an integer `n`, and for positive `c` and `w`. -/
theorem mul_rpow_of_int_or_pos {c w n : ℝ} (h : (∃ k : ℤ, n = k) ∨ 0 < c ∧ 0 < w) : (c * w) ^ n = c ^ n * w ^ n := by
  rcases h with ⟨k, rfl⟩ | ⟨hc, hw⟩
  · simp only [Real.rpow_intCast, mul_zpow]
  · exact Real.mul_rpow hc.le hw.le

/-- `(c x^q)^n/c^n` is positive for `x > 0`. -/
theorem monomial_power_ratio_pos_of_pos {c n q : ℝ} (hv : 0 < v) (h3 : (PowerExtension.realWithHeads E).powDefined c n) : 0 < (c * v ^ q) ^ n * (c ^ n)⁻¹ := by
  have w0 : 0 < v ^ q := Real.rpow_pos_of_pos hv _
  have C0 : c ^ n ≠ 0 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ h3
  rw [mul_rpow_of_int_or_pos (h3.elim (fun h => .inr ⟨h, w0⟩) fun h => .inl h.2), mul_comm (c ^ n), mul_assoc, mul_inv_cancel₀ C0, mul_one]
  exact Real.rpow_pos_of_pos w0 _

/-- `(c x^q)^n/c^n` is positive wherever it has a value, unless `n` and `q` are integers and `n q` is odd. -/
theorem monomial_power_ratio_pos {c n q : ℝ} (h1 : (PowerExtension.realWithHeads E).powDefined v q) (h2 : (PowerExtension.realWithHeads E).powDefined (c * v ^ q) n)
    (h3 : (PowerExtension.realWithHeads E).powDefined c n) (hq : (¬∃ k : ℤ, n = k) ∨ (¬∃ k : ℤ, q = k) ∨ ∃ k : ℤ, n * q * 2⁻¹ = k) :
    0 < (c * v ^ q) ^ n * (c ^ n)⁻¹ := by
  by_cases hn : ∃ k : ℤ, n = k
  · rcases h1 with hv | ⟨v0, j, rfl⟩
    · exact monomial_power_ratio_pos_of_pos hv h3
    · obtain ⟨l, hl⟩ := (hq.resolve_left (not_not.2 hn)).resolve_left (not_not.2 ⟨j, rfl⟩)
      have C0 : c ^ n ≠ 0 := (InterpretationLaws.realWithHeads E).alg.ne_zero _ _ h3
      rw [mul_rpow_of_int_or_pos (.inl hn), mul_comm (c ^ n), mul_assoc, mul_inv_cancel₀ C0, mul_one]
      obtain ⟨k, rfl⟩ := hn
      have e : j * k = 2 * l := by
        have : ((j * k : ℤ) : ℝ) = 2 * l := by push_cast; rw [← hl]; ring
        exact_mod_cast this
      rw [Real.rpow_intCast, Real.rpow_intCast, ← zpow_mul, e, zpow_mul]
      exact zpow_pos (by positivity) _
  · have c0 := h3.resolve_right fun h => hn h.2
    exact mul_pos (Real.rpow_pos_of_pos (h2.resolve_right fun h => hn h.2) _) (inv_pos.2 (Real.rpow_pos_of_pos c0 _))

/-- Over ℝ, no point left out: `n` and `q` are not both integers, or `n q` is even, or `1/(n q)` is an integer. -/
theorem monomialPowerHasRootAt_real_of_conditions (nq0 : env "n" * env "q" ≠ 0) (h1 : (PowerExtension.realWithHeads E).powDefined v (env "q"))
    (h2 : (PowerExtension.realWithHeads E).powDefined (env "c" * v ^ env "q") (env "n")) (h3 : (PowerExtension.realWithHeads E).powDefined (env "c") (env "n"))
    (hq : ((¬∃ k : ℤ, env "n" = k) ∨ ¬∃ k : ℤ, env "q" = k) ∨ (∃ k : ℤ, env "n" * env "q" * 2⁻¹ = k) ∨ ∃ k : ℤ, (env "n" * env "q")⁻¹ = k) :
    MonomialPowerHasRootAt (PowerExtension.realWithHeads E) env v := by
  by_cases h : (¬∃ k : ℤ, env "n" = k) ∨ (¬∃ k : ℤ, env "q" = k) ∨ ∃ k : ℤ, env "n" * env "q" * 2⁻¹ = k
  · exact monomialPowerHasRootAt_real h3 nq0 (monomial_power_ratio_pos h1 h2 h3 h)
  · push Not at h
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩, h⟩ := h
    obtain ⟨l, hl⟩ := (hq.resolve_left (by push Not; exact ⟨⟨i, hi⟩, j, hj⟩)).resolve_left (by push Not; exact h)
    exact (InterpretationLaws.realWithHeads E).monomialPowerHasRootAt_of_integers (k := i * j) h2 h3 nq0 (by rw [hi, hj]; push_cast; rfl) hl

/-- `(d y)^m` has a value where `(d x)^m` has one, if `m` is an integer or `d > 0`. -/
theorem powDefined_mul_root_real {d m y : ℝ} (h0 : (PowerExtension.realWithHeads E).powDefined (d * v) m) (y0 : y ≠ 0) (hy : 0 < v → 0 < y)
    (hm : (∃ k : ℤ, m = k) ∨ 0 < d) : (PowerExtension.realWithHeads E).powDefined (d * y) m := by
  have d0 : d ≠ 0 := left_ne_zero_of_mul ((InterpretationLaws.realWithHeads E).pow.ne_zero _ _ h0)
  by_cases h : ∃ k : ℤ, m = k
  · exact .inr ⟨mul_ne_zero d0 y0, h⟩
  · have hd := hm.resolve_left h
    exact .inl (mul_pos hd (hy ((mul_pos_iff_of_pos_left hd).1 (h0.resolve_right fun h' => h h'.2))))

end Real

/-- `(c x^q)^(1/k)/(c^(1/k) (x^(1/k))^(q - 1))` with `k = Denominator[n]`, which is `x^(1/k)` for `x > 0`. -/
def rootThroughDenominator : Expr :=
  .app2 .mul (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1)))))
    (.pow (.app2 .mul (.pow (.var "c") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1)))))
      (.pow (.pow (.var "x") (.app2 .mul (.int 1) (.pow (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1))))) (.int (-1)))

/-- `(a + b c^n (y^k)^(n q))^p` with `x` for `y`. -/
def binomialOfPowerOfRoot : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "c") (.var "n")))
    (.pow (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")]))) (.app2 .mul (.var "n") (.var "q"))))) (.var "p")

/-- `k y^(k - 1)` with `x` for `y`. -/
def derivativeOfPowerOfRoot : Expr := .app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.pow (.var "x") (.app2 .add (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])) (.int (-1))))

/-- The substitution `y = x^(1/k)` for `(a + b (c x^q)^n)^p`, wherever the powers of `c x^q` split. -/
theorem InterpretationLaws.root_through_denominator_substitution (L : InterpretationLaws I P) (hD : DenominatorHeadHasItsMeaning I) {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ binomialOfMonomialPower ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ binomialOfMonomialPower)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → PowersOfMonomialSplitAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → PowersOfPowerMultiplyAt P v (k : 𝕜)⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.var "I1") [("I1", .app2 .mul derivativeOfPowerOfRoot binomialOfPowerOfRoot)] [("I1", rootThroughDenominator)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  have hs := hs env hc
  have hF1 : ∀ v, TermIsDefined I P (Function.update env "x" v) F' → _ := fun v h => hF' _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ F').2.2 h)
  have hv1 : ∀ ρ, exprValue I P ρ F' = _ := fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ F').1.symm.trans (hv ρ)
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) hD (A := A) (m := "n") hq
  simp only [hv1, binomialOfMonomialPower, binomialOfPowerOfRoot, derivativeOfPowerOfRoot, rootThroughDenominator] at hF1 ⊢
  read_rule at den hF1 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q at hs hF1 ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have hF := hF.mono fun v h => hF1 _ h
  have key : ∀ v, Q (Function.update env "x" v) → P.powDefined v q → P.powDefined (c * P.pow v q) n → PowersOfMonomialSplitAt P c v q ∧ PowersOfPowerMultiplyAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v hq h1 h2
    obtain ⟨M, T⟩ := hs v hq h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, hq⟩ := hN
  obtain ⟨M, T, e⟩ := key t hq h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.2 hv.1.1.1 hv.1.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    
    linear_combination -(F) * e3

/-- The same with a factor `(d x)^m`. -/
theorem InterpretationLaws.root_through_denominator_substitution_with_factor (L : InterpretationLaws I P) (hD : DenominatorHeadHasItsMeaning I) {cs : List Condition} {F' : Expr} (Q : (String → 𝕜) → Prop)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower) ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower))
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → (∃ q₀ : ℚ, env "n" = q₀) ∧ ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → PowersOfMonomialSplitAt P (env "c") v (env "q") ∧ ∀ k : ℕ, k ≠ 0 → PowersOfPowerMultiplyAt P v (k : 𝕜)⁻¹) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.var "I1") [("I1", .app2 .mul derivativeOfPowerOfRoot (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "n")])))) (.var "m")) binomialOfPowerOfRoot))] [("I1", rootThroughDenominator)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  have hs := hs env hc
  have hF1 : ∀ v, TermIsDefined I P (Function.update env "x" v) F' → _ := fun v h => hF' _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ F').2.2 h)
  have hv1 : ∀ ρ, exprValue I P ρ F' = _ := fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff ρ F').1.symm.trans (hv ρ)
  have den : ∀ (A : String → 𝕜) (q₀ : ℚ), A "n" = q₀ → _ := fun A q₀ hq => DenominatorHeadHasItsMeaning.evalWithPowers_denominator_eq_den (P := P) hD (A := A) (m := "n") hq
  simp only [hv1, binomialOfMonomialPower, binomialOfPowerOfRoot, derivativeOfPowerOfRoot, rootThroughDenominator] at hF1 ⊢
  read_rule at den hF1 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "q" = q, env "d" = d, env "m" = m at hs hF1 ⊢
  obtain ⟨⟨q₀, hq⟩, hs⟩ := hs
  obtain ⟨d1, d2⟩ := den (fun _ => n) q₀ hq
  have k0 : (q₀.den : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 q₀.den_ne_zero
  have e1 : (q₀.den : 𝕜) + -1 = ((q₀.den - 1 : ℤ) : 𝕜) := by push_cast; ring
  simp only [d1, d2, one_mul, mul_one, true_and, e1]
  generalize hκ : (q₀.den : 𝕜) = κ at k0 ⊢
  refine ⟨1, fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹, fun v => rfl, fun t hF => ?_⟩
  have hF := hF.mono fun v h => hF1 _ h
  have key : ∀ v, Q (Function.update env "x" v) → P.powDefined v q → P.powDefined (c * P.pow v q) n → PowersOfMonomialSplitAt P c v q ∧ PowersOfPowerMultiplyAt P v κ⁻¹ ∧
      P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹ = P.pow v κ⁻¹ := by
    intro v hq h1 h2
    obtain ⟨M, T⟩ := hs v hq h1 h2
    have T := hκ ▸ T q₀.den q₀.den_ne_zero
    refine ⟨M, T, ?_⟩
    rw [M.pow, (T _).2, show q * κ⁻¹ = κ⁻¹ + κ⁻¹ * (q + -1) by ring, (L.alg.add _ _ _ (M.base _) (M.base _)).2]
    have a1 := L.alg.ne_zero _ _ (M.coeff κ⁻¹)
    have a2 := L.alg.ne_zero _ _ (M.base (κ⁻¹ * (q + -1)))
    generalize P.pow c κ⁻¹ = A at a1 ⊢
    generalize P.pow v (κ⁻¹ * (q + -1)) = B at a2 ⊢
    field_simp
  have hN := hF.self_of_nhds
  obtain ⟨⟨h0, ⟨h1, h2⟩, h3⟩, hq⟩ := hN
  obtain ⟨M, T, e⟩ := key t hq h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have Y0 := L.alg.ne_zero _ _ (M.base κ⁻¹)
  have hd : HasStrictDerivAt (fun v => P.pow (c * P.pow v q) κ⁻¹ * (P.pow c κ⁻¹ * P.pow (P.pow v κ⁻¹) (q + -1))⁻¹)
      (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) t := by
    refine ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id t) (M.base κ⁻¹)).congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp only [id]; field_simp
    · filter_upwards [hF] with v hv
      exact (key v hv.2 hv.1.2.1.1 hv.1.2.1.2).2.2.symm
  have pk : P.pow (P.pow t κ⁻¹) κ = t := by rw [(T _).2, inv_mul_cancel₀ k0]; exact L.pow.pow_one _
  have pd : P.powDefined (P.pow t κ⁻¹) κ := (T _).1
  have C0 := L.alg.ne_zero _ _ (M.coeff n)
  have e2 : b * P.pow c n * P.pow t (n * q) = b * P.pow (c * P.pow t q) n := by rw [M.pow, mul_comm q n]; ring
  have e3 : κ * P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * (κ⁻¹ * P.pow t κ⁻¹ * t⁻¹) = 1 := by
    have : P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹ = t := by
      rw [L.pow.pow_int, ← zpow_add_one₀ Y0, sub_add_cancel, ← L.pow.pow_int, Int.cast_natCast, hκ, pk]
    calc _ = κ * κ⁻¹ * (P.pow (P.pow t κ⁻¹) ((q₀.den - 1 : ℤ) : 𝕜) * P.pow t κ⁻¹) * t⁻¹ := by ring
      _ = 1 := by rw [this, mul_inv_cancel₀ k0, one_mul, mul_inv_cancel₀ v0]
  refine ⟨_, ?_, hd, mul_ne_zero (mul_ne_zero (inv_ne_zero k0) Y0) (inv_ne_zero v0), ?_, ?_, fun z => (one_mul z).symm⟩
  · exact ⟨⟨h1, k0, .inr (M.dom _)⟩, ⟨⟨k0, .inr (M.coeff _)⟩, ⟨k0, .inr (M.base _)⟩, (T _).1⟩, mul_ne_zero (L.alg.ne_zero _ _ (M.coeff _)) (L.alg.ne_zero _ _ (T _).1)⟩
  · dsimp only
    rw [e, pk, e2]
    exact ⟨L.pow.int_defined _ _ Y0, ⟨pd, h0⟩, ⟨M.coeff n, pd, .inr (M.base _)⟩, h3⟩
  · dsimp only
    rw [e, pk, e2, one_mul]
    generalize P.pow (a + b * P.pow (c * P.pow t q) n) p = F
    generalize P.pow (d * t) m = G
    linear_combination -(G * F) * e3

/-- Over ℝ: if `(a + b (c x^q)^n)^p` has a value somewhere, it has one near a point `s > 0`. -/
theorem exists_pos_of_binomial_of_monomial_power {E : HeadInterpretation ℝ} {a b c n p q t : ℝ} (h3 : (PowerExtension.realWithHeads E).powDefined c n) (q0 : q ≠ 0)
    (hab : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b * c ^ n) (h2 : 0 < c * t ^ q ∨ c * t ^ q ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h4 : 0 < a + b * (c * t ^ q) ^ n ∨ a + b * (c * t ^ q) ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ (PowerExtension.realWithHeads E).powDefined (c * v ^ q) n ∧ (PowerExtension.realWithHeads E).powDefined (a + b * (c * v ^ q) ^ n) p := by
  have hsplit : ∀ w : ℝ, (∃ k : ℤ, n = k) ∨ 0 < c ∧ 0 < w → a + b * (c * w) ^ n = a + b * c ^ n * (1 * w) ^ n := fun w h => by
    rw [mul_rpow_of_int_or_pos h, one_mul]; ring
  have c0 : c ≠ 0 := (InterpretationLaws.realWithHeads E).pow.ne_zero _ _ h3
  have h5 : (∃ k : ℤ, n = k) ∨ 0 < c ∧ 0 < t ^ q := by
    by_cases hn : ∃ k : ℤ, n = k
    · exact .inl hn
    · have hc := h3.resolve_right fun h => hn h.2
      exact .inr ⟨hc, (mul_pos_iff_of_pos_left hc).1 (h2.resolve_right fun h => hn h.2)⟩
  rw [hsplit _ h5] at h4
  obtain ⟨s, hs, h⟩ := exists_pos_of_binomial_of_monomial (c := 1) one_pos q0 hab
    (h5.symm.imp (fun h => by simpa using h.2) fun h => ⟨by simpa using right_ne_zero_of_mul (h2.elim ne_of_gt (·.1)), h⟩) h4
  refine ⟨s, hs, h.mono fun v ⟨v0, hw, h6⟩ => ⟨v0, ?_, ?_⟩⟩
  · rw [one_mul] at hw
    exact h3.imp (fun h => mul_pos h hw) fun h => ⟨mul_ne_zero c0 hw.ne', h.2⟩
  · rw [one_mul] at hw
    change 0 < _ ∨ _
    rw [hsplit _ (h3.symm.imp (·.2) fun h => ⟨h, hw⟩)]
    exact h6

/-- Over ℝ: where `x^q` is positive, so is `x` or `-x`, and `(-x)^q = x^q` in the second case. -/
theorem exists_sign_of_pow_pos {E : HeadInterpretation ℝ} {q t : ℝ} (h1 : (PowerExtension.realWithHeads E).powDefined t q) (hw : 0 < t ^ q) :
    ∃ ε : ℝ, ε * ε = 1 ∧ 0 < ε * t ∧ ∀ v : ℝ, (ε * v) ^ q = v ^ q := by
  rcases h1 with h | ⟨t0, j, rfl⟩
  · exact ⟨1, by norm_num, by simpa using h, fun v => by rw [one_mul]⟩
  · rcases t0.lt_or_gt with h | h
    · have hj : Even j := by
        by_contra hj
        rw [Int.not_even_iff_odd] at hj
        rw [Real.rpow_intCast] at hw
        exact absurd hw (not_lt.2 (hj.zpow_neg h).le)
      exact ⟨-1, by norm_num, by linarith, fun v => by rw [neg_one_mul, Real.rpow_intCast, Real.rpow_intCast, hj.neg_zpow]⟩
    · exact ⟨1, by norm_num, by simpa using h, fun v => by rw [one_mul]⟩

/-- A complex substitution rule with heads and without cuts, for functions with the listed meanings. -/
theorem substitutionHolds_of_admits_complex {r : CalculusRule} {hs : List HeadSemantics} {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex hs)
    (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = []) (h : r.HoldsForAllExponentsWithHeads hs .complex) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      r.x r.conditions r.body r.result r.integrals r.substs := by
  have h4 := h.2 E hE
  rw [hr.2.2] at h4
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.2.1, CalculusRule.HoldsForIntegrandWithPowers, hr.1] using h4

/-- `x^(1/k)` has no value at `x = -1` for `k = Denominator[1/2]`. -/
theorem not_definedWithPowers_rootThroughDenominator {E : HeadInterpretation ℂ} (hD : DenominatorHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    {A : String → ℂ} (hn : A "n" = ((1 / 2 : ℚ) : ℂ)) (hx : A "x" = -1) :
    ¬DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) A rootThroughDenominator := by
  have L := InterpretationLaws.complexWithHeads E
  have d := hD.evalWithPowers_denominator_eq_den (P := PowerExtension.complexWithHeads E) hn
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  simp only [rootThroughDenominator]
  read_rule at d ⊢
  rw [d.2, hx, show ((1 / 2 : ℚ).den : ℂ) = 2 by norm_num]
  intro h
  rcases h.2.1.2.1.2 with h1 | h1
  · exact absurd h1.1 (by decide)
  · rw [one_mul] at h1
    rcases h1 with h1 | ⟨-, k, hk⟩
    · simp [Complex.mem_slitPlane_iff] at h1
      linarith
    · exact two_inv_ne_int k hk

/-- `(x^2)^(1/2)` has no value at `x = i`, with an integer exponent 2. -/
theorem not_powDefined_sqrt_zpow_I (E : HeadInterpretation ℂ) : ¬(PowerExtension.complexWithHeads E).powDefined (Complex.I ^ (2 : ℤ)) ((2 : ℤ) : ℂ)⁻¹ := by
  rw [show Complex.I ^ (2 : ℤ) = -1 by simp [zpow_ofNat]]
  rintro (h | ⟨-, k, hk⟩)
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact two_inv_ne_int k (by simpa using hk)

/-- `(x^3)^(1/3)` has no real value at `x = -1`. -/
theorem not_powDefined_cbrt_neg_one (E : HeadInterpretation ℝ) : ¬(PowerExtension.realWithHeads E).powDefined ((-1 : ℝ) ^ (3 : ℤ)) ((3 : ℤ) : ℝ)⁻¹ := by
  rintro (h | ⟨-, k, hk⟩)
  · norm_num at h
  · have h1 : ((3 * k : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; rw [← hk]; norm_num
    have h2 : 3 * k = 1 := by exact_mod_cast h1
    omega

end OSR.Toolkit

module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowersOfXOutOfSums
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.MonomialTower
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.SubstitutionDomain

/-!
# The substitution of a root of `c x^q`

RUBI writes `∫ (a + b (c x^q)^n)^p dx` with the new variable `y = (c x^q)^(1/q)`, a constant times `x`.

* `IsRootOfMonomialAt`: what a new variable `y` needs at a point: `y' = y/x`, and `y^(n q)` is `(c x^q)^n`;
* `InterpretationLaws.binomial_power_substitution` and `InterpretationLaws.monomial_times_binomial_power_substitution`: the rule for each such `y`,
  the second with a factor `(d x)^m`;
* `rootOfMonomial_isRootOfMonomialAt_real`: over ℝ the printed `y` is right where `c x^q > 0`, for every `n`;
* `rootOfAbsoluteMonomial_isRootOfMonomialAt_real`: over ℝ `y = |c x^q|^(1/q)` is right for every `n` that is not an odd integer;
* `rootOfMonomial_isRootOfMonomialAt_complex`: over ℂ the printed `y` is right off the cut of `c x^q`, if `n q` is an integer or `1/q` is a real number
  from -1 to 1;
* `not_substitutionHoldsForAllExponents_of_variable_undefined` and `not_substitution_of_result_abs`: two ways to refute such a rule.
-/

@[expose] public section
noncomputable section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What a new variable `y` needs at `x = v`: it is a constant times `x` near `v`, and `y^(n q)` is `(c x^q)^n`. -/
structure IsRootOfMonomialAt (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (y : Expr) (v : 𝕜) : Prop where
  defined : TermIsDefined I P (Function.update env "x" v) y
  ne_zero : exprValue I P (Function.update env "x" v) y ≠ 0
  deriv : HasStrictDerivAt (fun w => exprValue I P (Function.update env "x" w) y) (exprValue I P (Function.update env "x" v) y * v⁻¹) v
  pow_defined : P.powDefined (exprValue I P (Function.update env "x" v) y) (env "n" * env "q")
  pow_eq : P.pow (exprValue I P (Function.update env "x" v) y) (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n")

/-- `(a + b (c x^q)^n)^p`. -/
def binomialOfMonomialPower : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.var "n")))) (.var "p")

/-- `(a + b y^(n q))^p` with `x` for `y`. -/
def binomialOfRoot : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .mul (.var "n") (.var "q"))))) (.var "p")

/-- **`∫ (a + b (c x^q)^n)^p dx = (x/y) ∫ (a + b y^(n q))^p dy`** for each `y` that is a root of `c x^q` in the sense of `IsRootOfMonomialAt`. -/
theorem InterpretationLaws.binomial_power_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' y : Expr} (Q : (String → 𝕜) → Prop)
    (hy : ((Expr.app2 .mul (.var "x") (.pow y (.int (-1)))).varList.all fun k => decide (k ≠ "I1")) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ binomialOfMonomialPower ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ binomialOfMonomialPower)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → IsRootOfMonomialAt I P env y v) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul (.app2 .mul (.var "x") (.pow y (.int (-1)))) (.var "I1"))
      [("I1", binomialOfRoot)] [("I1", y)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, hy⟩ hF' hv fun env hc t hF => ?_
  have hs := hs env hc
  simp only [binomialOfMonomialPower, binomialOfRoot] at hF ⊢
  read_rule at hF ⊢
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => w * (exprValue I P (Function.update env "x" w) y)⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨⟨h1, h2⟩, _⟩, hq⟩
    obtain ⟨_, Y0, hd, _, _⟩ := hs v hq h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    refine ((hasDerivAt_id v).mul (hd.hasDerivAt.inv Y0)).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    field_simp
    ring
  refine ⟨t * (exprValue I P (Function.update env "x" t) y)⁻¹, fun v => exprValue I P (Function.update env "x" v) y * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨⟨h1, h2⟩, h4⟩, hq⟩ hC
  obtain ⟨hD, Y0, hd, e1, e2⟩ := hs v hq h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  rw [← hC, e2]
  refine ⟨⟨hD, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨hD, Y0⟩, rfl⟩, ⟨.inr e1, h4⟩, ?_⟩
  generalize exprValue I P (Function.update env "x" v) y = Y at Y0 ⊢
  field_simp

/-- **The same with the factor `(d x)^m`.** -/
theorem InterpretationLaws.monomial_times_binomial_power_substitution (L : InterpretationLaws I P) {cs : List Condition} {F' y : Expr} (Q : (String → 𝕜) → Prop)
    (hy : ((Expr.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))
      (.pow (.app2 .mul (.var "d") (.pow y (.app2 .add (.var "m") (.int 1)))) (.int (-1)))).varList.all fun k => decide (k ≠ "I1")) = true)
    (hF' : ∀ ρ, DefinedWithPowers I P ρ F' → TermIsDefined I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower) ∧ Q ρ)
    (hv : ∀ ρ, evalWithPowers I P ρ F' = exprValue I P ρ (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) binomialOfMonomialPower))
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ v, Q (Function.update env "x" v) → P.powDefined v (env "q") →
      P.powDefined (env "c" * P.pow v (env "q")) (env "n") → IsRootOfMonomialAt I P env y v ∧ P.powDefined (exprValue I P (Function.update env "x" v) y) (env "m")) :
    SubstitutionHoldsForAllExponents I P "x" cs F' (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))
        (.pow (.app2 .mul (.var "d") (.pow y (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.var "I1"))
      [("I1", .app2 .mul (.pow (.var "x") (.var "m")) binomialOfRoot)] [("I1", y)] := by
  refine L.substitution_holds_with_locally_constant_factor Q ⟨by decide, hy⟩ hF' hv fun env hc t hF => ?_
  have hs := hs env hc
  simp only [binomialOfMonomialPower, binomialOfRoot] at hF ⊢
  read_rule at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "m" = m, env "p" = p at hF hs ⊢
  have hcst : ∀ᶠ v in 𝓝 t, HasDerivAt (fun w => P.pow (d * w) (m + 1) * (d * P.pow (exprValue I P (Function.update env "x" w) y) (m + 1))⁻¹) 0 v := by
    filter_upwards [hF] with v ⟨⟨h0, ⟨h1, h2⟩, _⟩, hq⟩
    obtain ⟨⟨_, Y0, hd, _, _⟩, h7⟩ := hs v hq h1 h2
    have v0 := L.pow.ne_zero _ _ h1
    have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h0)
    have h5 := L.pow.defined_of_eq_add_int (q := m + 1) 1 h7 (by push_cast; rfl)
    have h6 := L.pow.defined_of_eq_add_int (q := m + 1) 1 h0 (by push_cast; rfl)
    have Z0 := L.alg.ne_zero _ _ h5
    have k1 := (hasStrictDerivAt_powerExtension_comp L.pow ((hasStrictDerivAt_id v).const_mul d) h6).hasDerivAt
    have k2 := ((hasStrictDerivAt_powerExtension_comp L.pow hd h5).const_mul d).hasDerivAt.inv (mul_ne_zero d0 Z0)
    refine (k1.mul k2).congr_deriv ?_
    simp only [id, Pi.inv_apply]
    generalize P.pow (exprValue I P (Function.update env "x" v) y) (m + 1) = Z at Z0 ⊢
    generalize exprValue I P (Function.update env "x" v) y = Y at Y0 ⊢
    generalize P.pow (d * v) (m + 1) = X
    field_simp
    ring
  refine ⟨P.pow (d * t) (m + 1) * (d * P.pow (exprValue I P (Function.update env "x" t) y) (m + 1))⁻¹, fun v => exprValue I P (Function.update env "x" v) y * v⁻¹, ?_⟩
  filter_upwards [hF, eventually_const_of_hasDerivAt_zero hcst] with v ⟨⟨h0, ⟨h1, h2⟩, h4⟩, hq⟩ hC
  obtain ⟨⟨hD, Y0, hd, e1, e2⟩, h7⟩ := hs v hq h1 h2
  have v0 := L.pow.ne_zero _ _ h1
  have d0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ h0)
  have h5 := L.pow.defined_of_eq_add_int (q := m + 1) 1 h7 (by push_cast; rfl)
  have h6 := L.pow.defined_of_eq_add_int (q := m + 1) 1 h0 (by push_cast; rfl)
  rw [← hC, e2]
  refine ⟨⟨hD, hd, mul_ne_zero Y0 (inv_ne_zero v0)⟩, ⟨⟨h6, ⟨hD, h5⟩, mul_ne_zero d0 (L.alg.ne_zero _ _ h5)⟩, rfl⟩,
    ⟨h7, .inr e1, h4⟩, ?_⟩
  have p1 := L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + 1) 1 Y0 (by push_cast; rfl)
  have p2 := L.pow.pow_eq_pow_mul_zpow (p := m) (q := m + 1) 1 (mul_ne_zero d0 v0) (by push_cast; rfl)
  rw [p1, p2]
  have Z0 := L.alg.ne_zero _ _ h7
  generalize P.pow (exprValue I P (Function.update env "x" v) y) m = Z at Z0 ⊢
  generalize exprValue I P (Function.update env "x" v) y = Y at Y0 ⊢
  simp only [zpow_one]
  field_simp

/-- `(c x^q)^(1/q)`. -/
def rootOfMonomial : Expr := .pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "q"))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))

/-- What `(c x^q)^(1/q)` needs to be the new variable. -/
theorem InterpretationLaws.rootOfMonomial_isRootOfMonomialAt (L : InterpretationLaws I P) {env : String → 𝕜} {v : 𝕜} (q0 : env "q" ≠ 0)
    (h1 : P.powDefined v (env "q")) (h3 : P.powDefined (env "c" * P.pow v (env "q")) (env "q")⁻¹)
    (e1 : P.powDefined (P.pow (env "c" * P.pow v (env "q")) (env "q")⁻¹) (env "n" * env "q"))
    (e2 : P.pow (P.pow (env "c" * P.pow v (env "q")) (env "q")⁻¹) (env "n" * env "q") = P.pow (env "c" * P.pow v (env "q")) (env "n")) :
    IsRootOfMonomialAt I P env rootOfMonomial v := by
  have u0 := L.pow.ne_zero _ _ h3
  have v0 := L.pow.ne_zero _ _ h1
  have hx := hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1
  have hd := hasStrictDerivAt_powerExtension_comp L.pow (hx.const_mul (env "c")) h3
  constructor <;> simp only [rootOfMonomial] <;> read_rule
  · exact ⟨h1, q0, .inr (by simpa using h3)⟩
  · simpa using L.alg.ne_zero _ _ h3
  · simp only [one_mul]
    refine hd.congr_deriv ?_
    have c0 := left_ne_zero_of_mul u0
    have V0 := right_ne_zero_of_mul u0
    simp only [id]
    generalize P.pow (env "c" * P.pow v (env "q")) (env "q")⁻¹ = Y
    generalize P.pow v (env "q") = V at V0 ⊢
    field_simp
  · simpa using e1
  · simpa using e2

/-- `|c x^q|^(1/q)`. -/
def rootOfAbsoluteMonomial : Expr :=
  .pow (.app1 .abs (.app2 .mul (.var "c") (.pow (.var "x") (.var "q")))) (.app2 .mul (.int 1) (.pow (.var "q") (.int (-1))))

section Real

variable {E : HeadInterpretation ℝ} {env : String → ℝ} {v : ℝ}

/-- Over ℝ the root is right for every `n` where `c x^q` is positive. -/
theorem rootOfMonomial_isRootOfMonomialAt_real (q0 : env "q" ≠ 0) (h1 : (PowerExtension.realWithHeads E).powDefined v (env "q"))
    (hw : 0 < env "c" * v ^ env "q") :
    IsRootOfMonomialAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rootOfMonomial v :=
  (InterpretationLaws.realWithHeads E).rootOfMonomial_isRootOfMonomialAt q0 h1 (.inl hw) (.inl (Real.rpow_pos_of_pos hw _)) (by
    change ((env "c" * v ^ env "q") ^ (env "q")⁻¹) ^ (env "n" * env "q") = (env "c" * v ^ env "q") ^ env "n"
    rw [← Real.rpow_mul hw.le]; congr 1; field_simp)

/-- `c x^q` is positive where `(c x^q)^n` has a value, if `n` is not an integer, or if `c > 0` and `q` is not an odd integer. -/
theorem monomial_pos_of_powDefined {c q n : ℝ} (h1 : (PowerExtension.realWithHeads E).powDefined v q)
    (h2 : (PowerExtension.realWithHeads E).powDefined (c * v ^ q) n) (hc : (¬∃ k : ℤ, n = k) ∨ 0 < c)
    (hq : (¬∃ k : ℤ, n = k) ∨ (¬∃ k : ℤ, q = k) ∨ ∃ k : ℤ, q * 2⁻¹ = k) : 0 < c * v ^ q := by
  rcases h2 with h | ⟨-, hn⟩
  · exact h
  refine mul_pos (hc.resolve_left (not_not.2 hn)) ?_
  rcases h1 with h | ⟨v0, k, hk⟩
  · exact Real.rpow_pos_of_pos h _
  · obtain ⟨j, hj⟩ := (hq.resolve_left (not_not.2 hn)).resolve_left (not_not.2 ⟨k, hk⟩)
    have e : k = 2 * j := by
      have : (k : ℝ) = 2 * j := by rw [← hj, ← hk]; ring
      exact_mod_cast this
    rw [hk, e, Real.rpow_intCast, zpow_mul]
    exact zpow_pos (by positivity) _

theorem rootOfMonomial_pos (hw : 0 < env "c" * v ^ env "q") :
    0 < exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) rootOfMonomial := by
  simp only [rootOfMonomial]
  read_rule
  exact Real.rpow_pos_of_pos hw _

/-- Over ℝ the root of the absolute value is right for every `n` that is not an odd integer. -/
theorem rootOfAbsoluteMonomial_isRootOfMonomialAt_real (q0 : env "q" ≠ 0) (h1 : (PowerExtension.realWithHeads E).powDefined v (env "q"))
    (h2 : (PowerExtension.realWithHeads E).powDefined (env "c" * v ^ env "q") (env "n"))
    (hn : (¬∃ k : ℤ, env "n" = k) ∨ ∃ k : ℤ, env "n" = 2 * k) :
    IsRootOfMonomialAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env rootOfAbsoluteMonomial v ∧
      0 < exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) rootOfAbsoluteMonomial := by
  have L := InterpretationLaws.realWithHeads E
  have u0 : env "c" * v ^ env "q" ≠ 0 := L.pow.ne_zero _ _ h2
  have v0 : v ≠ 0 := L.pow.ne_zero _ _ h1
  have c0 := left_ne_zero_of_mul u0
  have V0 := right_ne_zero_of_mul u0
  have a0 := abs_pos.2 u0
  have hY := Real.rpow_pos_of_pos a0 (env "q")⁻¹
  have hx : HasStrictDerivAt (fun w : ℝ => w ^ env "q") (env "q" * v ^ env "q" * 1 / v) v := hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1
  have ha : HasStrictDerivAt (fun w : ℝ => |env "c" * w ^ env "q"|) ((SignType.sign (env "c" * v ^ env "q") : ℝ) * (env "c" * (env "q" * v ^ env "q" * 1 / v))) v :=
    HasStrictDerivAt.comp (h₂ := fun y : ℝ => |y|) v (hasStrictDerivAt_abs u0) (hx.const_mul (env "c"))
  have hd := hasStrictDerivAt_powerExtension_comp L.pow ha (.inl a0 : (PowerExtension.realWithHeads E).powDefined _ (env "q")⁻¹)
  have e : |env "c" * v ^ env "q"| ^ env "n" = (env "c" * v ^ env "q") ^ env "n" := by
    rcases hn with hn | ⟨k, hk⟩
    · rw [abs_of_pos (h2.resolve_right fun h => hn h.2)]
    · rw [hk, show (2 * (k : ℝ)) = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast, Real.rpow_intCast, (even_two_mul k).zpow_abs]
  refine ⟨?_, ?_⟩
  · constructor <;> simp only [rootOfAbsoluteMonomial] <;> read_rule
    · exact ⟨⟨h1, trivial⟩, q0, .inr (.inl a0)⟩
    · change |env "c" * v ^ env "q"| ^ (1 * (env "q")⁻¹) ≠ 0
      rw [one_mul]; exact hY.ne'
    · simp only [one_mul]
      refine hd.congr_deriv ?_
      change _ = |env "c" * v ^ env "q"| ^ (env "q")⁻¹ * v⁻¹
      change (env "q")⁻¹ * |env "c" * v ^ env "q"| ^ (env "q")⁻¹ * _ / |env "c" * v ^ env "q"| = _
      have hs : (SignType.sign (env "c" * v ^ env "q") : ℝ) / |env "c" * v ^ env "q"| = (env "c" * v ^ env "q")⁻¹ := by
        rcases u0.lt_or_gt with h | h
        · rw [sign_neg h, abs_of_neg h, SignType.coe_neg_one, neg_div_neg_eq, one_div]
        · rw [sign_pos h, abs_of_pos h]; simp
      rw [mul_div_assoc, mul_div_right_comm, hs]
      generalize |env "c" * v ^ env "q"| ^ (env "q")⁻¹ = Y
      generalize v ^ env "q" = V at V0 ⊢
      field_simp
    · change 0 < |env "c" * v ^ env "q"| ^ (1 * (env "q")⁻¹) ∨ _
      rw [one_mul]; exact .inl hY
    · change (|env "c" * v ^ env "q"| ^ (1 * (env "q")⁻¹)) ^ (env "n" * env "q") = (env "c" * v ^ env "q") ^ env "n"
      rw [one_mul, ← Real.rpow_mul a0.le, ← e]; congr 1; field_simp
  · simp only [rootOfAbsoluteMonomial]
    read_rule
    change 0 < |env "c" * v ^ env "q"| ^ (1 * (env "q")⁻¹)
    rw [one_mul]; exact hY

end Real

/-- Over ℂ, off the cut of `c x^q`, the root is right if `n q` is an integer, or if `1/q` is a real number from -1 to 1. -/
theorem rootOfMonomial_isRootOfMonomialAt_complex {E : HeadInterpretation ℂ} {env : String → ℂ} {v : ℂ} (q0 : env "q" ≠ 0)
    (h1 : (PowerExtension.complexWithHeads E).powDefined v (env "q")) (hw : env "c" * v ^ env "q" ∈ Complex.slitPlane)
    (hn : (∃ k : ℤ, env "n" * env "q" = k) ∨ ∃ r : ℝ, (env "q")⁻¹ = r ∧ |r| ≤ 1) :
    IsRootOfMonomialAt (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env rootOfMonomial v := by
  have L := InterpretationLaws.complexWithHeads E
  have h3 : (PowerExtension.complexWithHeads E).powDefined (env "c" * (PowerExtension.complexWithHeads E).pow v (env "q")) (env "q")⁻¹ := .inl hw
  rcases hn with ⟨k, hk⟩ | ⟨r, hr, r1⟩
  · refine L.rootOfMonomial_isRootOfMonomialAt q0 h1 h3 ?_ ?_ <;> rw [hk]
    · exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
    · rw [L.pow.pow_int, ← (L.alg.mul_int _ _ k h3).2, ← hk]; congr 1; field_simp
  · have h4 := PowersOfPowerMultiplyAt.complexWithHeads E (PowersOfPowerMultiplyAt.complex hw r1) (env "n" * env "q")
    rw [← hr] at h4
    refine L.rootOfMonomial_isRootOfMonomialAt q0 h1 h3 h4.1 (h4.2.trans ?_)
    congr 1; field_simp

/-- A substitution rule with one integral is wrong where its integrand has a value near `t` and its new variable has none at `t`. -/
theorem not_substitutionHoldsForAllExponents_of_variable_undefined {x n : String} {cs : List Condition} {F G H g : Expr} (env : String → 𝕜) (t : 𝕜)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F)
    (hg : ¬DefinedWithPowers I P (Function.update env x t) g) : ¬SubstitutionHoldsForAllExponents I P x cs F G [(n, H)] [(n, g)] := fun h =>
  hg (((h env hc t hF).1 (n, H) (List.mem_singleton_self _)).1.self_of_nhds g (by simp))

/-- Over ℂ, `x/|x|` is not constant near `x = 1`: its derivative there is not 0. -/
theorem not_hasDerivAt_zero_mul_inv_norm : ¬HasDerivAt (fun x : ℂ => x * ((‖x‖ : ℝ) : ℂ)⁻¹) 0 1 := by
  intro h
  have h1 : HasDerivAt (fun s : ℝ => (1 : ℂ) + s * Complex.I) Complex.I 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I).const_add 1
  have e : (1 : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = 1 := by simp
  have h2 : HasDerivAt (fun s : ℝ => ((1 : ℂ) + s * Complex.I) * ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ)⁻¹) 0 0 := by
    have := HasDerivAt.comp_of_eq (0 : ℝ) h h1 e.symm
    simpa [Function.comp_def] using this
  have h3 : HasDerivAt (fun s : ℝ => ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ)) 0 0 := by
    have h4 : HasDerivAt (fun s : ℝ => √(1 + s ^ 2)) 0 0 := by
      have h5 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
      simpa using h5.sqrt (by simp)
    have h6 : (fun s : ℝ => ‖(1 : ℂ) + s * Complex.I‖) = fun s => √(1 + s ^ 2) := by
      funext s
      rw [Complex.norm_def, Complex.normSq_apply]; simp; ring_nf
    have h10 : (fun s : ℝ => ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ)) = fun s : ℝ => ((√(1 + s ^ 2) : ℝ) : ℂ) := by
      funext s; rw [congrFun h6 s]
    rw [h10]
    simpa using h4.ofReal_comp
  have h7 := h2.mul h3
  have h8 : (fun s : ℝ => ((1 : ℂ) + s * Complex.I) * ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ)⁻¹ * ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ)) = fun s : ℝ => (1 : ℂ) + s * Complex.I := by
    funext s
    have : ((‖(1 : ℂ) + s * Complex.I‖ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, norm_ne_zero_iff]
      intro h; simpa using congrArg Complex.re h
    field_simp
  have h9 : HasDerivAt (fun s : ℝ => (1 : ℂ) + s * Complex.I) 0 0 := by
    rw [← h8]; exact h7.congr_deriv (by simp)
  exact Complex.I_ne_zero (h1.unique h9)

/-- The two conditions of the variants over ℂ: `s` is an integer, or `1/q` is a real number from -1 to 1. -/
theorem int_or_inverse_real_of_conditions {E : HeadInterpretation ℂ} {q s : ℂ}
    (h1 : (∃ k : ℤ, s = k) ∨ ¬q = 0 ∧ ((FieldInterpretation.complex.withHeadInterpretation E).lt q⁻¹ 1 ∨ 1 = q⁻¹))
    (h2 : (∃ k : ℤ, s = k) ∨ ¬q = 0 ∧ ((FieldInterpretation.complex.withHeadInterpretation E).lt (-1) q⁻¹ ∨ q⁻¹ = -1)) :
    (∃ k : ℤ, s = k) ∨ ∃ r : ℝ, q⁻¹ = r ∧ |r| ≤ 1 := by
  by_cases h : ∃ k : ℤ, s = k
  · exact .inl h
  · exact .inr (exists_real_eq_and_abs_le_one_of_complex_bounds (h1.resolve_left h).2 (h2.resolve_left h).2)

theorem rootOfMonomial_powDefined_complex {E : HeadInterpretation ℂ} {env : String → ℂ} {v m : ℂ} (hw : env "c" * v ^ env "q" ∈ Complex.slitPlane)
    (hm : (∃ k : ℤ, m = k) ∨ ∃ r : ℝ, (env "q")⁻¹ = r ∧ |r| ≤ 1) :
    (PowerExtension.complexWithHeads E).powDefined
      (exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rootOfMonomial) m := by
  have L := InterpretationLaws.complexWithHeads E
  have h3 : (PowerExtension.complexWithHeads E).powDefined (env "c" * (PowerExtension.complexWithHeads E).pow v (env "q")) (env "q")⁻¹ := .inl hw
  simp only [rootOfMonomial]
  read_rule
  rw [one_mul]
  rcases hm with ⟨k, rfl⟩ | ⟨r, hr, r1⟩
  · exact L.pow.int_defined _ _ (L.alg.ne_zero _ _ h3)
  · rw [hr]; exact (PowersOfPowerMultiplyAt.complexWithHeads E (PowersOfPowerMultiplyAt.complex hw r1) m).1

/-- Over ℝ, for `c > 0`: if `(a + b (c x^q)^n)^p` has a value somewhere, it has one near a point `s > 0`. -/
theorem exists_pos_of_binomial_of_monomial {a b c n p q t : ℝ} (hc : 0 < c) (hq : q ≠ 0) (hab : (∃ k : ℤ, p = k) ∨ 0 < a ∨ 0 < b)
    (h2 : 0 < c * t ^ q ∨ c * t ^ q ≠ 0 ∧ ∃ k : ℤ, n = k)
    (h3 : 0 < a + b * (c * t ^ q) ^ n ∨ a + b * (c * t ^ q) ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) :
    ∃ s : ℝ, 0 < s ∧ ∀ᶠ v in 𝓝 s, 0 < v ∧ 0 < c * v ^ q ∧ (0 < a + b * (c * v ^ q) ^ n ∨ a + b * (c * v ^ q) ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) := by
  obtain ⟨z, hz, h4⟩ : ∃ z : ℝ, 0 < z ∧ (0 < a + b * z ^ n ∨ a + b * z ^ n ≠ 0 ∧ ∃ k : ℤ, p = k) := by
    by_cases h : 0 < a ∨ 0 < b
    · obtain ⟨z, hz, h4, -⟩ := exists_pos_of_two_real_binomials h h h2 h3 h3
      exact ⟨z, hz, h4⟩
    · have hp := hab.resolve_right h
      have h0 : a + b * (c * t ^ q) ^ n ≠ 0 := h3.elim ne_of_gt (·.1)
      have h' : 0 < -a ∨ 0 < -b := by
        by_contra h5
        push Not at h h5
        have ha : a = 0 := le_antisymm h.1 (by linarith)
        have hb : b = 0 := le_antisymm h.2 (by linarith)
        exact h0 (by rw [ha, hb]; ring)
      have h6 : -a + -b * (c * t ^ q) ^ n ≠ 0 := fun h7 => h0 (by linarith)
      obtain ⟨z, hz, h4, -⟩ := exists_pos_of_two_real_binomials (p := p) (q := p) h' h' h2 (.inr ⟨h6, hp⟩) (.inr ⟨h6, hp⟩)
      have h8 : -a + -b * z ^ n ≠ 0 := h4.elim ne_of_gt (·.1)
      exact ⟨z, hz, .inr ⟨fun h7 => h8 (by linarith), hp⟩⟩
  have hs : 0 < (z / c) ^ q⁻¹ := Real.rpow_pos_of_pos (div_pos hz hc) _
  have e : c * ((z / c) ^ q⁻¹) ^ q = z := by rw [Real.rpow_inv_rpow (div_pos hz hc).le hq]; field_simp
  have k1 : ContinuousAt (fun v : ℝ => c * v ^ q) ((z / c) ^ q⁻¹) := continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inl hs.ne'))
  have k2 : ContinuousAt (fun v : ℝ => a + b * (c * v ^ q) ^ n) ((z / c) ^ q⁻¹) :=
    continuousAt_const.add (continuousAt_const.mul (k1.rpow_const (.inl (by rw [e]; exact hz.ne'))))
  refine ⟨_, hs, ?_⟩
  filter_upwards [lt_mem_nhds hs, k1.eventually (lt_mem_nhds (by change 0 < c * ((z / c) ^ q⁻¹) ^ q; rw [e]; exact hz) : ∀ᶠ y in _, (0 : ℝ) < y),
    (h4.elim (fun h => (k2.eventually (lt_mem_nhds (by simpa only [e] using h) : ∀ᶠ y in _, (0 : ℝ) < y)).mono fun v h => .inl h)
      fun h => (k2.eventually_ne (by simpa only [e] using h.1)).mono fun v h5 => .inr ⟨h5, h.2⟩ :
      ∀ᶠ v in 𝓝 ((z / c) ^ q⁻¹), 0 < a + b * (c * v ^ q) ^ n ∨ a + b * (c * v ^ q) ^ n ≠ 0 ∧ ∃ k : ℤ, p = k)] with v h5 h6 h7
  exact ⟨h5, h6, h7⟩

/-- A complex substitution rule without heads and cuts, for functions equal to 1. -/
theorem substitutionHolds_of_nil_complex {r : CalculusRule} (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutComplex = [])
    (h : r.HoldsForAllExponentsWithHeads [] .complex) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)) (PowerExtension.complexWithHeads (functionsEqualOne ℂ))
      r.x r.conditions r.body r.result r.integrals r.substs := by
  have h4 := h.2 (functionsEqualOne ℂ) (by simp [HeadInterpretation.Admits])
  rw [hr.2.2] at h4
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.2.1, CalculusRule.HoldsForIntegrandWithPowers, hr.1] using h4

/-- The same over ℝ. -/
theorem substitutionHolds_of_nil_real {r : CalculusRule} (hr : r.shape = .antiderivSubst ∧ r.excluded = [] ∧ r.offCutReal = [])
    (h : r.HoldsForAllExponentsWithHeads [] .real) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation (functionsEqualOne ℝ)) (PowerExtension.realWithHeads (functionsEqualOne ℝ))
      r.x r.conditions r.body r.result r.integrals r.substs := by
  have h4 := h.2 (functionsEqualOne ℝ) (by simp [HeadInterpretation.Admits])
  rw [hr.2.2] at h4
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.2.1, CalculusRule.HoldsForIntegrandWithPowers, hr.1] using h4

/-- `(x^2)^(1/2)` has no value at `x = i`. -/
theorem not_powDefined_sqrt_sq_I (E : HeadInterpretation ℂ) :
    ¬(PowerExtension.complexWithHeads E).powDefined (1 * (PowerExtension.complexWithHeads E).pow Complex.I 2) (1 * 2⁻¹) := by
  have e : 1 * (PowerExtension.complexWithHeads E).pow Complex.I 2 = -1 := by
    change 1 * Complex.I ^ (2 : ℂ) = -1
    rw [one_mul, Complex.cpow_ofNat, Complex.I_sq]
  rw [e, one_mul]
  rintro (h | ⟨-, k, hk⟩)
  · simp [Complex.mem_slitPlane_iff] at h
    linarith
  · exact two_inv_ne_int k hk

/-- `(-x^2)^(1/2)` has no real value at `x = 1`. -/
theorem not_powDefined_sqrt_neg_sq_real (E : HeadInterpretation ℝ) :
    ¬(PowerExtension.realWithHeads E).powDefined (-1 * (PowerExtension.realWithHeads E).pow 1 2) (1 * 2⁻¹) := by
  have e : -1 * (PowerExtension.realWithHeads E).pow 1 2 = -1 := by
    change -1 * (1 : ℝ) ^ (2 : ℝ) = -1
    rw [Real.one_rpow, mul_one]
  rw [e, one_mul]
  rintro (h | ⟨-, k, hk⟩)
  · linarith
  · exact one_half_ne_int (𝕜 := ℝ) k (by rw [← hk]; norm_num)

theorem complexWithHeads_zero_lt_one (E : HeadInterpretation ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 1 :=
  ⟨by simp, by simp, by simp⟩

theorem complexWithHeads_two_mul_inv_int (E : HeadInterpretation ℂ) : ∃ k : ℤ, 2 * (PowerExtension.complexWithHeads E).pow 2 (-1) = k :=
  ⟨1, by change (2 : ℂ) * (2 : ℂ) ^ (-1 : ℂ) = _; rw [Complex.cpow_neg_one]; norm_num⟩

/-- Over ℂ the rule with `y = |x|` is wrong at `x = 1`: two antiderivatives that differ by a constant give results that differ by `x/|x|`. -/
theorem not_substitution_of_result_abs {E : HeadInterpretation ℂ} {cs : List Condition} {F G H g : Expr} (env : String → ℂ)
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c)
    (hF : ∀ᶠ v in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F)
    (hG : ∀ (Φ : String → ℂ → ℂ) (v : ℂ), v ≠ 0 → evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env ["I1"] [("I1", g)] Φ "x" v) G =
        v * ((‖v‖ : ℝ) : ℂ)⁻¹ * Φ "I1" (‖v‖ : ℝ)) :
    ¬SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F G [("I1", H)] [("I1", g)] := fun h => by
  obtain ⟨-, h1⟩ := h env hc 1 hF
  obtain ⟨y, D, D', h2⟩ : ∃ y D D' : ℂ, ∀ f : ℂ → ℂ, HasDerivAt f D y → HasDerivAt (fun v : ℂ => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (assignmentWithSubstitutedIntegralValuesWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env ["I1"] [("I1", g)] (fun _ => f) "x" v) G) D' 1 :=
    ⟨_, _, _, fun f hf => (h1 (fun _ => f) fun i hi => by obtain rfl := List.mem_singleton.1 hi; exact hf).2⟩
  have key : ∀ K : ℂ, HasDerivAt (fun v : ℂ => v * ((‖v‖ : ℝ) : ℂ)⁻¹ * (D * ((‖v‖ : ℝ) : ℂ) + K)) D' 1 := fun K => by
    refine (h2 (fun z => D * z + K) (by simpa using ((hasDerivAt_id' y).const_mul D).add_const K)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with v hv
    exact (hG (fun _ z => D * z + K) v hv).symm
  refine not_hasDerivAt_zero_mul_inv_norm (((key 1).sub (key 0)).congr_deriv (sub_self _) |>.congr_of_eventuallyEq (.of_forall fun v => ?_))
  simp only [Pi.sub_apply]
  ring

end OSR.Toolkit

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_04_02.ProofsRules001To021OfXPowerAndPowerOfXPowerSumByReduction -- shake: keep (proof discovery)

/-!
# `x^m (a x^q + b x^n + c x^r)^p` for `q = n - 1` and `r = n + 1`

The reduction with `m + p (n - 1) = 1` holds for the exponents `n - 1`, `n` and `n + 1`, which its result has. The printed rule admits every
`q < n` with `r = 2 n - q`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- RUBI 1.2.4.2 #7 for the exponents `q = n - 1`, `n` and `n + 1`. -/
def rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate : CalculusRule := { rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction with
  id := rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.id ++ "ConsecutiveExponentsNondegenerate"
  conditions := rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.conditions ++ [.eq (.var "q") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))]
  description := "RUBI 1.2.4.2 #7, with the condition q = n - 1" }

/-- The rule with `q = n - 1` in any field with laws of interpretation. Instance: `a = b = c = 1`, `n = 2`, `q = 1`, `r = 3`, `m = p = 1/2`, at `x = 1`. -/
theorem rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.conditions rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.body rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.result rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate, rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r, env "p" = p at *
  obtain ⟨hr, -, hp, -, -, -, -, -, -, hm, -, -, -, -, c0, -, rfl⟩ := hc
  obtain rfl : r = n + 1 := by linear_combination hr
  have p1 : p + 1 ≠ 0 := fun h => hp ⟨-1, by push_cast; linear_combination h⟩
  obtain ⟨H4, ⟨⟨-, H6⟩, -⟩, H8⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + 1) (r := P.pow x n * x) 1 1 H6 rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H4 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n) (r := P.pow x m * (P.pow x n)⁻¹) 1 (-1) 0 H4 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * n + -1) (r := P.pow x m * (P.pow x n)⁻¹ * x⁻¹) 1 (-1) (-1) H4 H6
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := n + -1 * 1 + -1) (r := P.pow x n * (x ^ 2)⁻¹) 1 (-2) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp7 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp8 := L.shift (v := x) (e := n + 1 + -1) (r := P.pow x n) 1 0 H6 rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2] at H8 ⊢
  have hp9 := L.shift (v := a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) (e := p + 1)
      (r := P.pow (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) p * (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x))) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp10 := L.shift (v := a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) (e := p + 1 + -1)
      (r := P.pow (a * (P.pow x n * x⁻¹) + b * P.pow x n + c * (P.pow x n * x)) p) 1 0 H8 rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp9.2, hp10.2]
  refine ⟨⟨hp3.1, ⟨⟨hp1.1, H6⟩, hp2.1⟩, H8⟩, ⟨⟨⟨hp4.1, ⟨⟨hp1.1, H6⟩, hp2.1⟩, hp9.1⟩, mul_ne_zero (mul_ne_zero two_ne_zero c0) p1⟩, mul_ne_zero two_ne_zero c0⟩, ?_⟩
  have hX : P.pow x n ≠ 0 := L.pow_ne H6
  have hx : x ≠ 0 := L.pow.ne_zero _ _ H6
  generalize P.pow x n = X at *
  generalize P.pow x m = M at *
  generalize P.pow (a * (X * x⁻¹) + b * X + c * (X * x)) p = Y at *
  obtain rfl : m = 1 - p * (n - 1) := by linear_combination hm
  field_simp
  ring

/-- Instance: `a = b = c = 1`, `n = 2`, `q = 1`, `r = 3`, `m = p = 1/2`, at `x = 1`. -/
theorem rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate_holds_real : rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.HoldsForAllExponents .real := rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate_holds_of_laws InterpretationLaws.real

/-- Instance: `a = b = c = 1`, `n = 2`, `q = 1`, `r = 3`, `m = p = 1/2`, at `x = 1`. -/
theorem rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate_holds_complex : rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReductionConsecutiveExponentsNondegenerate_holds_of_laws InterpretationLaws.complex

/-- One half is not an integer. -/
private theorem not_int_half_real (n : ℤ) : (2⁻¹ : ℝ) ≠ n := fun h => by
  have h1 : (2 * n : ℝ) = 1 := by rw [← h]; norm_num
  have h2 : 2 * n = 1 := by exact_mod_cast h1
  omega

/-- One half is not an integer. -/
private theorem not_int_half_complex (n : ℤ) : (2⁻¹ : ℂ) ≠ n := fun h => by
  have h1 : (2 * n : ℂ) = 1 := by rw [← h]; norm_num
  have h2 : 2 * n = 1 := by exact_mod_cast h1
  omega

/-- The printed rule fails over ℝ with `a = -12`, `b = c = m = n = 1`, `q = -1`, `r = 3`, `p = 1/2`, at `x = 2`: the integrand is `2 √4`, and the
residual integrand is `√(-6)`. -/
theorem rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction_not_holds_real : ¬rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "a" then -12 else if s = "q" then -1 else if s = "r" then 3 else if s = "p" then 1 / 2 else 1
  have hcs : ∀ c ∈ rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real]
    exact ⟨by norm_num, fun n hn => not_int_half_real n ((intValue?_eq_some_iff _ _).1 hn), by norm_num, ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, by norm_num⟩, ⟨2⁻¹, by norm_num⟩, ⟨-1, by norm_num⟩⟩
  have hF : ∀ᶠ v in 𝓝 (2 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v) rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.body := by
    simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real, Function.update]
    have h0 : ∀ᶠ v : ℝ in 𝓝 2, 0 < v := lt_mem_nhds (by norm_num)
    have h1 : ∀ᶠ v : ℝ in 𝓝 2, 0 < -(12 * v ^ (-1 : ℝ)) + v + v ^ 3 := by
      have hc : ContinuousAt (fun v : ℝ => -(12 * v ^ (-1 : ℝ)) + v + v ^ 3) 2 := by fun_prop (disch := norm_num)
      refine hc.eventually (lt_mem_nhds ?_)
      show (0 : ℝ) < -(12 * 2 ^ (-1 : ℝ)) + 2 + 2 ^ 3
      rw [Real.rpow_neg_one]
      norm_num
    exact ⟨h0.mono fun _ h => .inl h, ⟨⟨h0.mono fun _ h => .inl h, h0.mono fun _ h => .inl h⟩, h0.mono fun _ h => .inl h⟩, h1.mono fun _ h => .inl h⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).self_of_nhds
  simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, DefinedWithPowers, evalWithPowers, env, PowerExtension.real, FieldInterpretation.real, Function.update] at hG
  rw [show (1 + 1 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hG
  rcases hG with hG | ⟨-, k, hk⟩
  · norm_num at hG
  · exact not_int_half_real k hk

/-- The printed rule fails over ℂ with `a = -12`, `b = c = m = n = 1`, `q = -1`, `r = 3`, `p = 1/2`, at `x = 2`: the integrand is `2 √4`, and the
residual integrand is `√(-6)`. -/
theorem rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction_not_holds_complex : ¬rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "a" then -12 else if s = "q" then -1 else if s = "r" then 3 else if s = "p" then 1 / 2 else 1
  have hcs : ∀ c ∈ rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex]
    exact ⟨by norm_num, fun n hn => not_int_half_complex n ((intValue?_eq_some_iff _ _).1 hn), by norm_num, ⟨1, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩,
      ⟨1, by norm_num⟩, ⟨2⁻¹, by norm_num⟩, ⟨-1, by norm_num⟩⟩
  have hF : ∀ᶠ v in 𝓝 (2 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v) rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction.body := by
    simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex, Function.update]
    have h0 : ∀ᶠ v : ℂ in 𝓝 2, v ∈ Complex.slitPlane := Complex.isOpen_slitPlane.mem_nhds (by simp [])
    have h1 : ∀ᶠ v : ℂ in 𝓝 2, -(12 * v ^ (-1 : ℂ)) + v + v ^ 3 ∈ Complex.slitPlane := by
      have h2 : (2 : ℂ) ∈ Complex.slitPlane := by simp []
      have hc : ContinuousAt (fun v : ℂ => -(12 * v ^ (-1 : ℂ)) + v + v ^ 3) 2 := by
        have e1 := continuousAt_cpow_const (b := (-1 : ℂ)) h2
        exact ((e1.const_mul 12).neg.add continuousAt_id).add (continuousAt_id.pow 3)
      refine hc.eventually (Complex.isOpen_slitPlane.mem_nhds ?_)
      show -(12 * (2 : ℂ) ^ (-1 : ℂ)) + 2 + 2 ^ 3 ∈ Complex.slitPlane
      rw [Complex.cpow_neg_one]
      norm_num [Complex.mem_slitPlane_iff]
    exact ⟨h0.mono fun _ h => .inl h, ⟨⟨h0.mono fun _ h => .inl h, h0.mono fun _ h => .inl h⟩, h0.mono fun _ h => .inl h⟩, h1.mono fun _ h => .inl h⟩
  have hG := ((h env hcs 2 hF).1 _ (List.mem_singleton.2 rfl)).self_of_nhds
  simp [rubi01_02_04_02Rule007XPowerTimesPowerOfXPowerSumReduction, DefinedWithPowers, evalWithPowers, env, PowerExtension.complex, FieldInterpretation.complex, Function.update] at hG
  rw [show (1 + 1 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast] at hG
  rcases hG with hG | ⟨-, k, hk⟩
  · norm_num [Complex.mem_slitPlane_iff] at hG
  · exact not_int_half_complex k hk

end OSR.Rubi

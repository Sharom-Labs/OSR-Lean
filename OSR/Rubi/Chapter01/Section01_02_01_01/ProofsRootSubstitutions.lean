module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRules001To025AndVersion4_16Rules002To012
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.2.1.1: substitutions with cube and fourth roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A quadratic polynomial without two real zeros is positive for `c > 0`, except at a double zero. -/
theorem Section01_02_01_01.quadratic_pos_of_discriminant_nonpos {a b c v : ℝ} (hw : b + 2 * c * v ≠ 0) (hc : 0 < c)
    (hd : 0 < 4 * a * c + -1 * b ^ 2 ∨ 4 * a * c + -1 * b ^ 2 = 0) : 0 < a + b * v + c * v ^ 2 := by
  have h1 : 0 < (b + 2 * c * v) ^ 2 := by positivity
  have h2 : 0 ≤ 4 * a * c + -1 * b ^ 2 := hd.elim le_of_lt fun h => h.ge
  have h3 : 0 < 4 * c * (a + b * v + c * v ^ 2) := by nlinarith
  exact (mul_pos_iff_of_pos_left (by positivity)).1 h3

/-- The zero of `b + 2 c x` is an isolated point, unless `b = c = 0`. -/
theorem Section01_02_01_01.quadratic_derivative_zeros_isolated (E : HeadInterpretation ℝ) {cs : List Condition} {F : Expr}
    (hc : ∀ env, AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env cs → env "b" ≠ 0 ∨ env "c" ≠ 0) :
    ExcludedPointsAreIsolatedForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs F [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))] := by
  intro env h t _ e he
  obtain rfl := List.mem_singleton.1 he
  have h0 := hc env ((InterpretationLaws.realWithHeads E).allConditionsHold_of_conditions h)
  have hs : ∀ v : ℝ, evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v)
      (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x"))) = env "b" + 2 * env "c" * v := fun v => by simp [evalWithPowers]
  simp only [hs]
  refine Filter.Eventually.mono ?_ fun v hv => ⟨⟨trivial, ⟨trivial, trivial⟩, trivial⟩, hv⟩
  have hw : Continuous fun v : ℝ => env "b" + 2 * env "c" * v := by fun_prop
  by_cases h1 : env "b" + 2 * env "c" * t = 0
  · refine eventually_nhdsWithin_of_forall fun v hv h2 => hv ?_
    have c0 : env "c" ≠ 0 := fun c0 => by simp [c0] at h0 h1; exact h0 h1
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero c0) (by linear_combination h2 - h1)
  · exact nhdsWithin_le_nhds (hw.continuousAt.eventually_ne h1)

theorem rubi01_02_01_01Rule022QuadraticPowerSubstitution_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_02_01_01Rule022QuadraticPowerSubstitution.conditions
      (undefinedAtZerosOf rubi01_02_01_01Rule022QuadraticPowerSubstitution.body [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]) rubi01_02_01_01Rule022QuadraticPowerSubstitution.result rubi01_02_01_01Rule022QuadraticPowerSubstitution.integrals rubi01_02_01_01Rule022QuadraticPowerSubstitution.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_02_01_01Rule022QuadraticPowerSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2, -⟩ := hc
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hF.mono fun v hv => hv.1.elim id fun h =>
    Section01_02_01_01.quadratic_pos_of_discriminant_nonpos hv.2 (h1.resolve_left fun h0 => h0 h.2) ((or_assoc.1 h2).resolve_left fun h0 => h0 h.2)
  have ut := hu.self_of_nhds
  have w0 : b + 2 * c * t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, sn, sd, -⟩ := rpow_unit_fraction_facts (q := 1 * 4⁻¹) 4 ut (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v + c * v ^ 2) ^ (1 * 4⁻¹ : ℝ))
      ((b + 2 * c * t) * (1 * 4⁻¹) * (a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
    refine (HasDerivAt.rpow_const (p := 1 * 4⁻¹) h (.inl ut.ne')).congr_deriv ?_
    simp only [id, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have r : b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ 4 = (b + 2 * c * t) ^ 2 := by
    rw [sn]; ring
  have e : (4 : ℝ) * (p + 1) + -1 * 1 = 4 * p + (3 : ℕ) := by push_cast; ring
  have hw : Continuous fun v : ℝ => b + 2 * c * v := by fun_prop
  refine ⟨_, _, 4 * (|b + 2 * c * t| / (b + 2 * c * t)), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hz : Continuous fun w : ℝ => b ^ 2 + -1 * 4 * a * c + 4 * c * w ^ 4 := by fun_prop
    have h0 : 0 < b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ 4 := by rw [r]; positivity
    filter_upwards [hz.continuousAt.eventually_const_lt h0, eventually_gt_nhds s0] with w h1 h2
    exact ⟨.inr (.inl h2), h1.le, (Real.sqrt_pos.2 h1).ne'⟩
  · rw [r, sd, e, Real.rpow_add s0, Real.rpow_natCast, Real.sqrt_sq_eq_abs,
      show (a + b * t + c * t ^ 2) ^ p = ((a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ)) ^ (4 * p) by
        rw [← Real.rpow_mul ut.le]; congr 1; ring]
    generalize (a + b * t + c * t ^ 2) ^ (1 * 4⁻¹ : ℝ) = s at *
    have h1 := abs_ne_zero.2 w0
    rw [← sn]
    generalize |b + 2 * c * t| = W at *
    generalize b + 2 * c * t = w at *
    generalize s ^ (4 * p) = S
    field_simp
  · filter_upwards [hw.continuousAt.eventually (eventually_abs_eq_sign_mul w0)] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨sq_nonneg _, v0⟩, ?_⟩
    rw [Real.sqrt_sq_eq_abs, hv]
    field_simp

theorem rubi01_02_01_01Rule023QuadraticPowerSubstitution_holds_real_with_heads_aux (E : HeadInterpretation ℝ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" rubi01_02_01_01Rule023QuadraticPowerSubstitution.conditions
      (undefinedAtZerosOf rubi01_02_01_01Rule023QuadraticPowerSubstitution.body [(.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))]) rubi01_02_01_01Rule023QuadraticPowerSubstitution.result rubi01_02_01_01Rule023QuadraticPowerSubstitution.integrals rubi01_02_01_01Rule023QuadraticPowerSubstitution.substs := by
  refine (InterpretationLaws.realWithHeads E).substitution_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_02_01_01Rule023QuadraticPowerSubstitution, undefinedAtZerosOf] at hc hF ⊢
  read_real at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  obtain ⟨h1, h2, -⟩ := hc
  have hu : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hF.mono fun v hv => hv.1.elim id fun h =>
    Section01_02_01_01.quadratic_pos_of_discriminant_nonpos hv.2 (h1.resolve_left fun h0 => h0 h.2) ((or_assoc.1 h2).resolve_left fun h0 => h0 h.2)
  have ut := hu.self_of_nhds
  have w0 : b + 2 * c * t ≠ 0 := hF.self_of_nhds.2
  obtain ⟨s0, sn, sd, -⟩ := rpow_unit_fraction_facts (q := 1 * 3⁻¹) 3 ut (by norm_num)
  have dy : HasDerivAt (fun v : ℝ => (a + b * v + c * v ^ 2) ^ (1 * 3⁻¹ : ℝ))
      ((b + 2 * c * t) * (1 * 3⁻¹) * (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ - 1 : ℝ)) t := by
    have h := (((hasDerivAt_id t).const_mul b).const_add a).add ((hasDerivAt_pow 2 t).const_mul c)
    refine (HasDerivAt.rpow_const (p := 1 * 3⁻¹) h (.inl ut.ne')).congr_deriv ?_
    simp only [id, Pi.add_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    ring
  have r : b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ 3 = (b + 2 * c * t) ^ 2 := by
    rw [sn]; ring
  have e : (3 : ℝ) * (p + 1) + -1 * 1 = 3 * p + (2 : ℕ) := by push_cast; ring
  have hw : Continuous fun v : ℝ => b + 2 * c * v := by fun_prop
  refine ⟨_, _, 3 * (|b + 2 * c * t| / (b + 2 * c * t)), dy, hu.mono fun v hv => .inr (.inl hv), fun v => rfl, ?_, ?_, ?_⟩
  · have hz : Continuous fun w : ℝ => b ^ 2 + -1 * 4 * a * c + 4 * c * w ^ 3 := by fun_prop
    have h0 : 0 < b ^ 2 + -1 * 4 * a * c + 4 * c * ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ 3 := by rw [r]; positivity
    filter_upwards [hz.continuousAt.eventually_const_lt h0, eventually_gt_nhds s0] with w h1 h2
    exact ⟨.inr (.inl h2), h1.le, (Real.sqrt_pos.2 h1).ne'⟩
  · rw [r, sd, e, Real.rpow_add s0, Real.rpow_natCast, Real.sqrt_sq_eq_abs,
      show (a + b * t + c * t ^ 2) ^ p = ((a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ)) ^ (3 * p) by
        rw [← Real.rpow_mul ut.le]; congr 1; ring]
    generalize (a + b * t + c * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = s at *
    have h1 := abs_ne_zero.2 w0
    rw [← sn]
    generalize |b + 2 * c * t| = W at *
    generalize b + 2 * c * t = w at *
    generalize s ^ (3 * p) = S
    field_simp
  · filter_upwards [hw.continuousAt.eventually (eventually_abs_eq_sign_mul w0)] with v ⟨v0, hv⟩ Φ
    refine ⟨⟨sq_nonneg _, v0⟩, ?_⟩
    rw [Real.sqrt_sq_eq_abs, hv]
    field_simp

theorem rubi01_02_01_01Rule022QuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule022QuadraticPowerSubstitution.heads rubi01_02_01_01Rule022QuadraticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule022QuadraticPowerSubstitution.heads], fun E _ => ⟨Section01_02_01_01.quadratic_derivative_zeros_isolated E fun env h => by simpa [rubi01_02_01_01Rule022QuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using h.2.2, rubi01_02_01_01Rule022QuadraticPowerSubstitution_holds_real_with_heads_aux E⟩⟩

theorem rubi01_02_01_01Rule023QuadraticPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule023QuadraticPowerSubstitution.heads rubi01_02_01_01Rule023QuadraticPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Rule023QuadraticPowerSubstitution.heads], fun E _ => ⟨Section01_02_01_01.quadratic_derivative_zeros_isolated E fun env h => by simpa [rubi01_02_01_01Rule023QuadraticPowerSubstitution, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using h.2.2, rubi01_02_01_01Rule023QuadraticPowerSubstitution_holds_real_with_heads_aux E⟩⟩

end OSR.Rubi

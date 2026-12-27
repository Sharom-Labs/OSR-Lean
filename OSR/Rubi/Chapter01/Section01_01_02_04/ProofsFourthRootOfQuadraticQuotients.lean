module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuarticPositive
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Real primitives involving a fourth root of a quadratic binomial. -/

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower OSR.FractionalPower.RealRule Filter Topology

/-- Use a logarithm of an absolute value in place of the printed inverse hyperbolic tangent. -/
def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "a")) (.var "d")) (.pow (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3))) (.int (-1)))) (.app2 .add (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))))
  description := "Fourth-root antiderivative with a real logarithm of an absolute value" }

def rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = d = 1`, `c = -2`, at `x = 2`. -/
theorem rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_04Rule017XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [pr, p1, p3, p4, ar, ad, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqneg⟩, a0, b0, _, d0⟩ := hc
  have hqpos : 0 < -b ^ 2 * a⁻¹ := by simpa only [neg_mul] using neg_pos.2 hqneg
  simp only [neg_one_mul, one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = -b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]
    exact rpow_quarter hqpos
  generalize (-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = -b ^ 2 := by
    rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 3) (Or.inr rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) (hJ : c + d * v ^ 2 ≠ 0) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    fourth_root_negative_constant_slopes (W := W) (x := v) a0 H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne']) (fun z => mul_ne_zero b0 hJ (by rw [factor v H.2.1, z, mul_zero]))
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ htJ
  refine ⟨_, _, (ht.2.2.const_mul (b * (√2 * a * d * q ^ 3)⁻¹)), ?_, ?_⟩
  · rw [(fourth_root_square_cube htQ).2]
    change t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹ =
      b * (√2 * a * d * q ^ 3)⁻¹ *
        (√2 * q ^ 3 * a * t ^ 2 / (W t ^ 3 * (a + W t ^ 4)))
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := fun z => mul_ne_zero b0 htJ (by rw [factor t H.2.1, z, mul_zero])
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -t ^ 2 * hs
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hn := (slopes v hQ hJ).1
    have hd := right_ne_zero_of_mul hn
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (simp only [← sub_eq_add_neg];
         simpa only [W, neg_one_mul, ← sub_eq_add_neg, ne_eq, inv_eq_zero] using hd)
    · simp only [sub_eq_add_neg, neg_one_mul, W]

/-- Use a logarithm of an absolute value in place of the printed inverse hyperbolic tangent. -/
def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.var "d")) (.int (-1)))) (.app2 .add (.app1 .arctan (.app2 .mul (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2)))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.var "a") (.pow (.int 4) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .add (.pow (.pow (.var "a") (.pow (.int 4) (.int (-1)))) (.int 2)) (.pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1)))) (.int 2))))) (.int (-1)))))))))
  description := "Fourth-root antiderivative with a real logarithm of an absolute value" }

def rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 1`. -/
theorem rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_04Rule014XOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [pr, p1, p3, p4, ar, ad, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ha, b0, _, d0⟩ := hc
  let A := a ^ (4⁻¹ : ℝ)
  have A0 : 0 < A := Real.rpow_pos_of_pos ha _
  have A4 : A ^ 4 = a := by rw [← Real.rpow_natCast]; exact rpow_quarter ha
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 1) (Or.inl rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (A ^ 4 + W v ^ 4) := by
    rw [A4]
    linear_combination he - d * hw
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := fourth_root_numerator_x_slopes A0 H.1
  refine ⟨_, _, (ht.2.comp t H.2.2).const_mul (-(√2 * A * d)⁻¹), ?_, ?_⟩
  · simp only [one_mul]
    change t * (W t * (c + d * t ^ 2))⁻¹ = -(√2 * A * d)⁻¹ *
      (-(2 * √2 * A * W t ^ 2) / (A ^ 4 + W t ^ 4) * (b * t / (2 * W t ^ 3)))
    have w0 : 0 < W t := H.1
    have y0 : A ^ 4 + W t ^ 4 ≠ 0 := by positivity
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize A ^ 4 + w ^ 4 = y at hs y0 ⊢
    field_simp [w0.ne', A0.ne', R0, d0, htJ, y0]
    linear_combination -t * hs
  · filter_upwards [hF'] with v ⟨hQ, _⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hn := (fourth_root_numerator_x_slopes A0 hW).1
    have hd := right_ne_zero_of_mul hn
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | exact Or.inr ha | exact Or.inr hQ | positivity |
        (simp only [neg_one_mul, ← sub_eq_add_neg];
         first | simpa only [ne_eq, inv_eq_zero] using hd | exact hn)

    · simp only [sub_eq_add_neg, neg_one_mul, A, W, Function.comp_apply]

/-- Use partial fractions with positive quadratic logarithm arguments. Unlike the
printed angular quotients, this form is regular at `x = 0`. -/
def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm : CalculusRule := { rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.var "b")) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.int 1))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.int 4) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))))))))))
  description := "Fourth-root antiderivative with positive logarithm arguments, including at zero" }

def rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.conditions rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.body rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedFormRegularLogarithmicForm, rubi01_01_02_04Rule016XSquaredOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  simp only [pr, p1, p3, p4, ar, ad, lr, ld, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqpos⟩, a0, b0, _, d0⟩ := hc
  have ha : 0 < a := inv_pos.mp (pos_of_mul_pos_right hqpos (sq_nonneg b))
  simp only [one_mul, neg_one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]; exact rpow_quarter hqpos
  generalize (b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = b ^ 2 := by rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 3) (Or.inr rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    quartic_positive_substitution_slopes (W := W) (x := v) ha H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne'])
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ
  refine ⟨_, _, (ht.2.2.2.const_mul (√2 * b * (q ^ 3 * a * d)⁻¹)), ?_, ?_⟩
  · rw [(fourth_root_square_cube htQ).2]
    change t ^ 2 * (W t ^ 3 * (c + d * t ^ 2))⁻¹ = _
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := by have w : 0 < W t := H.1; positivity
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -t ^ 2 * hs
  · filter_upwards [hF'] with v ⟨hQ, _⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have H := slopes v hQ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (first | exact H.1 | simpa only [W, neg_one_mul, ← sub_eq_add_neg] using H.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, one_mul, W]


end OSR.Rubi

module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads : List HeadSemantics := []

/-- Instance: `a = c = b = 1`, `d = -1`, at `x = 0`. -/
theorem rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.body rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, abs_defined_real, ln_abs_real, ln_defined_abs_real, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨hk, b0, d0⟩ := hc
  have K : 0 < -1 * d * b⁻¹ := by simpa only [neg_one_mul, neg_mul, one_mul] using neg_pos.2 hk.2
  obtain ⟨-, -, q3, -, q0⟩ := rpow_thirds K
  generalize (-1 * d * b⁻¹) ^ (3⁻¹ : ℝ) = q at *
  -- the quotient of the two cube roots, at every point near t
  have near : ∀ v, 0 < a + b * v → 0 < c + d * v → (-1 * q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹) ^ 3 ≠ 1 := by
    intro v hu hv z
    have u3 := (rpow_thirds hu).1
    have v3 := (rpow_thirds hv).1
    have z : (-1 * q) ^ 3 * (a + b * v) = c + d * v := by
      rw [mul_pow, mul_pow, inv_pow, u3, v3, mul_inv_eq_one₀ hv.ne'] at z
      exact z
    have h : 0 < q ^ 3 := by rw [q3]; exact K
    have h := mul_pos h hu
    nlinarith [z]
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧ 0 < c + d * v := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hu, hv⟩ := hF'.self_of_nhds
  obtain ⟨u3, -, -, r0, -⟩ := rpow_thirds hu
  obtain ⟨v3, v2, -, t0, -⟩ := rpow_thirds hv
  have dU : HasDerivAt (fun v : ℝ => a + b * v) b t := by simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have dV : HasDerivAt (fun v : ℝ => c + d * v) d t := by simpa using ((hasDerivAt_id t).const_mul d).const_add c
  let Y : ℝ → ℝ := fun v => -1 * q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹
  have hY := (cube_root_quotient_pow_three_and_hasDerivAt (q := -1 * q) dU dV rfl rfl hu hv).2
  have y1 : Y t ≠ 1 := fun z => near t hu hv (by change (Y t)^3 = 1; rw [z]; norm_num)
  refine ⟨fun v => -1 * q * d⁻¹ * (-1 * √3 * Real.arctan (1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹) + -1 * (3 * 2⁻¹ * Real.log (Y v - 1))) +
      -1 * (-1 * q) * (2 * d)⁻¹ * Real.log (c + d * v), _,
    (((hasDerivAt_cube_root_quotient y1).comp t hY).const_mul _).fun_add ((dV.log hv.ne').const_mul _), ?_, ?_⟩
  · rw [v2]
    have h := cube_root_quotient_value (q := -1 * q) (b := b) (d := d) (r := (a + b * t) ^ (1 * 3⁻¹ : ℝ)) (t := (c + d * t) ^ (1 * 3⁻¹ : ℝ))
      (by rw [mul_pow, q3]; field_simp) d0 r0.ne' t0.ne' (near t hu hv)
    rw [u3, v3] at h
    simp only [Y] at h ⊢
    rw [← h]
    ring
  · filter_upwards [hF'] with v ⟨hu, hv⟩
    obtain ⟨-, -, -, r0, -⟩ := rpow_thirds hu
    obtain ⟨v3, -, -, t0, -⟩ := rpow_thirds hv
    have y1 : Y v - 1 ≠ 0 := sub_ne_zero.2 fun z => near v hu hv (by change (Y v)^3 = 1; rw [z]; norm_num)
    have s0 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have l0 : 0 < q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ + 1 := by positivity
    have l2 : Real.log (q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ + 1) = Real.log (Y v - 1) := by
      rw [← Real.log_neg_eq_log]; congr 1; simp only [Y]; ring
    have a1 : 1 * (√3)⁻¹ + -1 * 2 * q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * (√3 * (c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ = 1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹ := by simp only [Y]; field_simp
    have hv' := hv.ne'
    have t0' := t0.ne'
    refine ⟨?_, by rw [l2, a1]; ring⟩
    repeat' apply And.intro
    all_goals first | assumption | positivity

/-- Use a real logarithm of an absolute value, and require nonproportional linear factors. -/
def rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := "integration.rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm"
  conditions := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions ++ [(.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0))]
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.var "d") (.int (-1)))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))) (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.app2 .mul (.int (-1)) (.int 1)))))))
  description := "Cube-root quotient antiderivative with a real logarithm of an absolute value" }

def rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.conditions rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.body rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_thirds E u).1
  have p2 := fun u => (real_with_heads_pow_defined_thirds E u).2.1
  have p3 := fun u => (real_with_heads_pow_defined_thirds E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [one_third_int_or_iff, or_iff_of_two_thirds_not_int, inv_three_int_or_iff, pr, p1, p2, p3, ar, ad, realWithHeads_lt, lr, ld, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨hk, b0, d0, rho0⟩ := hc
  have K : 0 < d * b⁻¹ := hk.2
  obtain ⟨-, -, q3, -, q0⟩ := rpow_thirds K
  generalize (d * b⁻¹) ^ (3⁻¹ : ℝ) = q at *

  -- the quotient of the two cube roots, at every point near t
  have near : ∀ v, 0 < a + b * v → 0 < c + d * v → (q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹) ^ 3 ≠ 1 := by
    intro v hu hv z
    have u3 := (rpow_thirds hu).1
    have v3 := (rpow_thirds hv).1
    have z : (q) ^ 3 * (a + b * v) = c + d * v := by
      rw [mul_pow, mul_pow, inv_pow, u3, v3, mul_inv_eq_one₀ hv.ne'] at z
      exact z
    rw [q3] at z
    have z : d * (a + b * v) = b * (c + d * v) := by field_simp at z; linear_combination z
    exact rho0 (by linear_combination -z)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧ 0 < c + d * v := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hu, hv⟩ := hF'.self_of_nhds
  obtain ⟨u3, -, -, r0, -⟩ := rpow_thirds hu
  obtain ⟨v3, v2, -, t0, -⟩ := rpow_thirds hv
  have dU : HasDerivAt (fun v : ℝ => a + b * v) b t := by simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have dV : HasDerivAt (fun v : ℝ => c + d * v) d t := by simpa using ((hasDerivAt_id t).const_mul d).const_add c
  let Y : ℝ → ℝ := fun v => q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹
  have hY := (cube_root_quotient_pow_three_and_hasDerivAt (q := q) dU dV rfl rfl hu hv).2
  have y1 : Y t ≠ 1 := fun z => near t hu hv (by change (Y t)^3 = 1; rw [z]; norm_num)
  refine ⟨fun v => q * d⁻¹ * (-1 * √3 * Real.arctan (1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹) + -1 * (3 * 2⁻¹ * Real.log (Y v - 1))) +
      -1 * (q) * (2 * d)⁻¹ * Real.log (c + d * v), _,
    (((hasDerivAt_cube_root_quotient y1).comp t hY).const_mul _).fun_add ((dV.log hv.ne').const_mul _), ?_, ?_⟩
  · rw [v2]
    have h := cube_root_quotient_value (q := q) (b := b) (d := d) (r := (a + b * t) ^ (1 * 3⁻¹ : ℝ)) (t := (c + d * t) ^ (1 * 3⁻¹ : ℝ))
      (by rw [q3]; field_simp) d0 r0.ne' t0.ne' (near t hu hv)
    rw [u3, v3] at h
    simp only [Y] at h ⊢
    rw [← h]
    ring
  · filter_upwards [hF'] with v ⟨hu, hv⟩
    obtain ⟨-, -, -, r0, -⟩ := rpow_thirds hu
    obtain ⟨v3, -, -, t0, -⟩ := rpow_thirds hv
    have y1 : Y v - 1 ≠ 0 := sub_ne_zero.2 fun z => near v hu hv (by change (Y v)^3 = 1; rw [z]; norm_num)
    have s0 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have l1 : q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ + -1 * 1 = Y v - 1 := by simp only [Y]; ring
    have l2 := congrArg Real.log l1
    have l3 := l1 ▸ y1
    have a1 : 2 * q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * (√3 * (c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ + 1 * (√3)⁻¹ = 1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹ := by simp only [Y]; field_simp; ring
    have hv' := hv.ne'
    have t0' := t0.ne'
    refine ⟨?_, by rw [l2, a1]; ring⟩
    repeat' apply And.intro
    all_goals first | assumption | positivity

/-- Use a real logarithm of an absolute value; the determinant is already nonzero. -/
def rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := "integration.rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm"
  result := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.result
  description := "Cube-root quotient antiderivative with a real logarithm of an absolute value" }

def rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

def rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.heads], fun E hE => ?_⟩
  have H := rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm_holds_real.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.conditions rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.body rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.result at H
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.conditions rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.body rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm.result
  intro env hc t hF
  refine H env (fun cond hcond => hc cond ?_) t hF
  simp only [rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm, rubi01_01_01_02Rule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAbsoluteValueForm, rubi01_01_01_02UnreleasedRule038OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hcond ⊢
  tauto

/-- Instance: `a = c = b = 1`, `d = -1`, at `x = 0`. -/
theorem rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.heads], fun E hE => ?_⟩
  have H := rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm_holds_real.2 E hE
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.body rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.result at H
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.body rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.result
  intro env hc t hF
  refine H env (fun cond hcond => hc cond ?_) t hF
  simp only [rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hcond ⊢
  tauto

end OSR.Rubi

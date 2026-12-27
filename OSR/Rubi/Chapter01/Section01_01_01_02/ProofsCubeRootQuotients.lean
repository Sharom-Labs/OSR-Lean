module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.ComplexCubeRootQuotient
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.IntegerLiterals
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

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed expression and leave out the cuts of its two logarithms and arctangent. -/
def rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.id ++ "AwayFromBranchCuts"
  conditions := rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.conditions ++
    [.ne (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))]
  offCutComplex := [.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")),
    .app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.int 1),
    .app2 .add (.int 1) (.pow (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.pow (.var "b") (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))) (.int 2))] }

def rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem complex_thirds_domain (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

private theorem complex_two_thirds_domain (E : HeadInterpretation ℂ) (z : ℂ) :
    ((PowerExtension.complexWithHeads E).powDefined z (2 * 3⁻¹)) ↔ z ∈ Complex.slitPlane := by
  change z ∈ Complex.slitPlane ∨ (z ≠ 0 ∧ ∃ k : ℤ, (2 * 3⁻¹ : ℂ) = k) ↔ _
  refine or_iff_left_of_imp fun ⟨_, k, h⟩ => ?_
  exact ((or_iff_of_two_thirds_not_int (Q := fun _ => True) (p := False)).1 (.inl ⟨k, h, trivial⟩)).elim

private theorem complex_sqrt_three_sq : ComplexFunctions.sqrt (3 : ℂ) ^ 2 = 3 := by
  apply InterpretationLaws.complex.root_sq
  exact ⟨intValue_complex_two, Or.inl (by simp)⟩

private theorem rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.body rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF e he => ?_
  simp only [rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
    forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  set K := PowerDerivativeLaws.complexWithHeads E
  have pr (u p : ℂ) : (PowerExtension.complexWithHeads E).pow u p = u ^ p := rfl
  have gt (u v : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).lt u v ↔ u.im = 0 ∧ v.im = 0 ∧ u.re < v.re := Iff.rfl
  have toInt (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).toInt? u = intValue? u := rfl
  simp only [toInt, intValue_complex_neg_one, Option.some.injEq, exists_eq_left, Int.reduceLT, true_implies, zpow_neg_one, K.pow_neg_one, one_mul, intValue?_eq_some_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complex_thirds_domain, complex_two_thirds_domain, pr, gt, Complex.zero_re, Complex.zero_im, true_and, and_true] at hc hF
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  obtain ⟨⟨_, qim, qneg⟩, b0, d0, det⟩ := hc
  let Q := (-d * b⁻¹) ^ (3⁻¹ : ℂ)
  let q := -Q
  let S := ComplexFunctions.sqrt (3 : ℂ)
  have sq0 : S ≠ 0 := by intro h; have e := complex_sqrt_three_sq; change S ^ 2 = 3 at e; norm_num [h] at e
  have qdom : -d * b⁻¹ ∈ Complex.slitPlane := by
    have h := Complex.ofReal_mem_slitPlane.2 (neg_pos.mpr qneg)
    rw [Complex.ofReal_neg, show (((d * b⁻¹).re : ℝ) : ℂ) = d * b⁻¹ by apply Complex.ext <;> simp [qim, b, d], ← neg_mul] at h
    exact h
  have q0 : q ≠ 0 := neg_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero qdom)))
  have hu := hF.mono fun v hv => hv.1.1.2
  have hv := hF.mono fun v hv => hv.1.2.2
  obtain ⟨dL, dA⟩ := complex_cube_root_quotient_varies (q := q) (s := S) (k := -1) det q0 sq0 (neg_ne_zero.mpr one_ne_zero) hu hv
  have sq (u : ℂ) : (FieldInterpretation.complex.withHeadInterpretation E).root u 2 = ComplexFunctions.sqrt u := rfl
  have sr : (FieldInterpretation.complex.withHeadInterpretation E).rootDefined 3 2 :=
    ⟨intValue_complex_two, .inl (by simp)⟩
  have idNeg (u : ℂ) (h : u ≠ 0) : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → u ≠ 0) :=
    ⟨-1, by simp, fun _ => h⟩
  have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := ⟨-1, by simp, fun _ => trivial⟩
  rcases he with rfl | rfl | rfl
  · refine ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], .inl ?_⟩
    refine ⟨fun _ => d, .of_forall fun v => ⟨?_, d0⟩⟩
    simpa only [evalWithPowers, Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_self, mul_one] using
        ((hasDerivAt_id' v).const_mul d).const_add c
  · refine ⟨?_, .inl ?_⟩
    · filter_upwards [hu, hv] with v hU hV
      read_rule
      simp only [K.pow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff,
        complex_thirds_domain, pr, sq, neg_one_mul, mul_one, K.pow_two, Int.reduceLT, true_implies]
      let z := (c + d * v) ^ (3⁻¹ : ℂ)
      have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
      refine ⟨⟨⟨.inl (idNeg b b0), .inl at3, qdom⟩, .inl at3, hU⟩, ⟨.inl at3, hV⟩, .inl (idNeg z z0)⟩
    · simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, pr, one_mul, mul_one, neg_one_mul, ← sub_eq_add_neg]
      have eq (v : ℂ) : (-1 : ℂ) * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹ - 1) =
          Q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹ + 1 := by dsimp only [q]; ring
      convert dL using 1
      funext v
      exact (eq v).symm
  · refine ⟨?_, ?_⟩
    · filter_upwards [hu, hv] with v hU hV
      read_rule
      simp only [K.pow_neg_one, one_mul, toInt, inv_three_int_or_iff, intValue?_eq_some_iff,
        complex_thirds_domain, pr, sq, neg_one_mul, mul_one, K.pow_two, Int.reduceLT, true_implies]
      let z := (c + d * v) ^ (3⁻¹ : ℂ)
      have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
      refine ⟨?_, .inl ⟨2, by norm_num, by omega⟩⟩
      repeat' first | assumption | exact Or.inl at3 | exact Or.inl (idNeg b b0) |
        exact Or.inl (idNeg (S * z) (mul_ne_zero sq0 z0)) | exact Or.inl (idNeg S sq0) | apply And.intro
    · simp only [evalWithPowers, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
        Function.update_self, Int.cast_ofNat, Int.cast_neg, Int.cast_one, K.pow_neg_one, K.pow_two, pr, sq, one_mul, mul_one, neg_one_mul]
      have eq (v : ℂ) : S⁻¹ + (-2) * Q * (a + b * v) ^ (3⁻¹ : ℂ) *
          (S * (c + d * v) ^ (3⁻¹ : ℂ))⁻¹ =
            (1 + 2 * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹)) * S⁻¹ := by
        rw [mul_inv_rev]; dsimp only [q]; ring
      dsimp only [Q, q, S, a, b, c, d] at eq
      simp_rw [eq]
      exact dA

/-- Instance: `a = c = d = 1`, `b = -1`, at `x = 0`. -/
theorem rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result (by decide) (by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads])
    (fun E _ => rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_thin E) fun E _ env hc t hF hC => ?_
  simp only [rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc,
    forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  have pr (u p : ℂ) : (powerAwayFromLogCut E).pow u p = u ^ p := rfl
  have toInt (u : ℂ) : (complexAwayFromLogCut E).toInt? u = intValue? u := rfl
  have gt (u v : ℂ) : (complexAwayFromLogCut E).lt u v ↔ u.im = 0 ∧ v.im = 0 ∧ u.re < v.re := Iff.rfl
  have sq (u : ℂ) : (complexAwayFromLogCut E).root u 2 = ComplexFunctions.sqrt u := rfl
  have sr : (complexAwayFromLogCut E).rootDefined 3 2 := ⟨intValue_complex_two, .inl (by simp)⟩
  have ac (u : ℂ) : (complexAwayFromLogCut E).arctan u = ComplexFunctions.arctan u := rfl
  have ad (u : ℂ) : (complexAwayFromLogCut E).arctanDefined u ↔ 1 + u ^ 2 ∈ Complex.slitPlane := Iff.rfl
  have lc (u : ℂ) : (complexAwayFromLogCut E).ln u = Complex.log u := rfl
  have ld (u : ℂ) : (complexAwayFromLogCut E).lnDefined u ↔ u ∈ Complex.slitPlane := Iff.rfl
  have pd (z : ℂ) : (powerAwayFromLogCut E).powDefined z (3⁻¹) ↔ z ∈ Complex.slitPlane := complex_thirds_domain E z
  have pd₂ (z : ℂ) : (powerAwayFromLogCut E).powDefined z (2 * 3⁻¹) ↔ z ∈ Complex.slitPlane := complex_two_thirds_domain E z
  have pneg (z : ℂ) : z ^ (-1 : ℂ) = z⁻¹ := by simpa only [Int.cast_neg, Int.cast_one, zpow_neg_one] using Complex.cpow_intCast z (-1)
  have ptwo (z : ℂ) : z ^ (2 : ℂ) = z ^ (2 : ℕ) := Complex.cpow_natCast z 2
  simp only [pr, pneg, ptwo, toInt, intValue?_eq_some_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int,
    pd, pd₂, gt, sq, ac, ad, lc, ld, Complex.zero_re, Complex.zero_im, true_and, and_true, one_mul, mul_one,
    neg_one_mul, ← sub_eq_add_neg] at hc hF hC ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let Q := (-d * b⁻¹) ^ (3⁻¹ : ℂ)
  let q := -Q
  let S := ComplexFunctions.sqrt (3 : ℂ)
  obtain ⟨⟨_, qim, qneg⟩, b0, d0, _⟩ := hc
  have sq0 : S ≠ 0 := by intro h; have e := complex_sqrt_three_sq; change S ^ 2 = 3 at e; norm_num [h] at e
  have qdom : -d * b⁻¹ ∈ Complex.slitPlane := by
    have h := Complex.ofReal_mem_slitPlane.2 (neg_pos.mpr qneg)
    rw [Complex.ofReal_neg, show (((d * b⁻¹).re : ℝ) : ℂ) = d * b⁻¹ by apply Complex.ext <;> simp [qim, b, d], ← neg_mul] at h
    exact h
  have q3 : q ^ 3 * b = d := by
    have h : Q ^ 3 * b = -d := by
      change ((-d * b⁻¹) ^ (3⁻¹ : ℂ)) ^ 3 * b = -d
      rw [← Complex.cpow_nat_mul, show (↑(3 : ℕ) * 3⁻¹ : ℂ) = 1 by norm_num, Complex.cpow_one,
        mul_assoc, inv_mul_cancel₀ b0, mul_one]
    change (-Q) ^ 3 * b = d
    linear_combination -h
  have hu := hF.mono fun v hv => hv.1.1.2
  have lin (z m : ℂ) : HasDerivAt (fun v => z + m * v) m t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul m).const_add z
  have idNeg (u : ℂ) (h : u ≠ 0) : (∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → u ≠ 0)) :=
    ⟨-1, by simp, fun _ => h⟩
  have at3 : ∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True) := ⟨-1, by simp, fun _ => trivial⟩
  have arg (v : ℂ) : S⁻¹ + (-2) * Q * (a + b * v) ^ (3⁻¹ : ℂ) * (S * (c + d * v) ^ (3⁻¹ : ℂ))⁻¹ =
      (1 + 2 * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹)) * S⁻¹ := by
    rw [mul_inv_rev]; dsimp only [q]; ring
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, hC] with v hU ⟨hV, hL, hA⟩
    let z := (c + d * v) ^ (3⁻¹ : ℂ)
    have z0 : z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hV))
    have qd : ((∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → b ≠ 0)) ∨ (powerAwayFromLogCut E).powDefined b (-1)) ∧
        ((∃ n : ℤ, (-1 : ℂ) = n ∧ (n < 0 → True)) ∨ (powerAwayFromLogCut E).powDefined 3 (-1)) ∧
        -d * b⁻¹ ∈ Complex.slitPlane := ⟨.inl (idNeg b b0), .inl at3, qdom⟩
    have den := mul_ne_zero (two_ne_zero (α := ℂ)) d0
    repeat' first
      | assumption
      | exact Or.inl at3
      | exact Or.inl (idNeg d d0)
      | exact Or.inl (idNeg (2 * d) den)
      | exact Or.inl (idNeg (S * z) (mul_ne_zero sq0 z0))
      | exact Or.inl (idNeg S sq0)
      | exact Or.inl (idNeg z z0)
      | apply And.intro
  · obtain ⟨hV, hL, hA⟩ := hC.self_of_nhds
    have eq (v : ℂ) : (-1 : ℂ) * (q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹ - 1) =
        Q * (a + b * v) ^ (3⁻¹ : ℂ) * ((c + d * v) ^ (3⁻¹ : ℂ))⁻¹ + 1 := by dsimp only [q]; ring
    dsimp only [Q, q, S, a, b, c, d] at arg
    rw [arg] at hA
    have D := hasDerivAt_complex_cube_root_quotient (q := q) (k := -1) (lin a b) (lin c d) hu.self_of_nhds hV q3 d0
      complex_sqrt_three_sq hA (by simpa only [eq] using hL)
    have pp (z : ℂ) : z ^ (2 * 3⁻¹ : ℂ) = (z ^ (3⁻¹ : ℂ)) ^ 2 := Complex.cpow_nat_mul z 2 3⁻¹
    rw [pp]
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    dsimp only
    rw [eq, ← arg]
    rw [mul_inv_rev]
    ring

/-- The same cuts as the released formula, with the original nonproportionality guard. -/
def rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm with
  id := rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm.id ++ "AwayFromBranchCuts"
  offCutComplex := rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.offCutComplex }

def rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = c = d = 1`, `b = -1`, at `x = 0`. -/
theorem rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts : rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.HoldsOffAllCutsWithHeads rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads .complex := by
  refine ⟨by simp [rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.heads, AllHeadsHaveMeaning], fun E e => ?_⟩
  have h := rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts_holds_off_all_cuts.2 E e
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have hc (env : String → ℂ) (h : ∀ c ∈ rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c) :
      ∀ c ∈ rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers I P env c := by
    simp only [rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02UnreleasedRule039OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedFormAwayFromBranchCuts, rubi01_01_01_02Rule040OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsClosedForm, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at h ⊢
    read_rule at h ⊢
    refine ⟨h.2.1, h.2.2.1, h.2.2.2, fun eq => h.1 ?_⟩
    rw [eq]
    ring
  refine ⟨?_, ?_⟩
  · intro env H
    exact h.1 env (hc env H)
  · intro env H
    exact h.2 env (hc env H)

end OSR.Rubi

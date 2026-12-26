module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Require the denominator and the real cube-root coefficient to exist. -/
def rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm with
  id := "integration.rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm"
  conditions := rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.conditions ++ [.gt (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f")))) (.int 0), .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)]
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .add (.app2 .mul (.int 1) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1))))))) (.pow (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.pow (.int 3) (.int (-1))))) (.app1 .ln (.app1 .abs (.app2 .add (.app2 .mul (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f"))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int (-1)))) (.pow (.int 3) (.int (-1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))))) (.pow (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "f")))) (.int (-1)))))
  description := "Three-linear cube-root antiderivative with real logarithms of absolute values" }

def rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = f = 1`, `c = 2`, `e = -1`, at `x = 0`. -/
theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.heads rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.conditions rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.body rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm, rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm, List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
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
  obtain ⟨-, -, -, hk, hr⟩ := hc
  have δ0 : d * e + -1 * c * f ≠ 0 := left_ne_zero_of_mul hk.ne'
  have ε0 : b * e + -1 * a * f ≠ 0 := right_ne_zero_of_mul hk.ne'
  have K : 0 < (d * e + -1 * c * f) * (b * e + -1 * a * f)⁻¹ := by
    rw [show (d * e + -1 * c * f) * (b * e + -1 * a * f)⁻¹ = (d * e + -1 * c * f) * (b * e + -1 * a * f) * ((b * e + -1 * a * f) ^ 2)⁻¹ by field_simp]; positivity
  obtain ⟨-, -, q3, -, q0⟩ := rpow_thirds K
  generalize ((d * e + -1 * c * f) * (b * e + -1 * a * f)⁻¹) ^ (3⁻¹ : ℝ) = q at *
  have ρ0 : b * c + -1 * a * d ≠ 0 := hr
  -- the quotient of the two cube roots, at every point near t
  have near : ∀ v, 0 < a + b * v → 0 < c + d * v → e + f * v ≠ 0 → (q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹) ^ 3 ≠ 1 := by
    intro v hu hv hw z
    have u3 := (rpow_thirds hu).1
    have v3 := (rpow_thirds hv).1
    have z : (q) ^ 3 * (a + b * v) = c + d * v := by
      rw [mul_pow, mul_pow, inv_pow, u3, v3, mul_inv_eq_one₀ hv.ne'] at z
      exact z
    have z : (d * e + -1 * c * f) * (a + b * v) = (b * e + -1 * a * f) * (c + d * v) := by
      rw [q3] at z
      generalize εeq : b * e + -1 * a * f = ε at ε0 z ⊢
      field_simp at z
      simpa only [neg_one_mul, neg_mul, one_mul] using z
    exact mul_ne_zero ρ0 hw (by linear_combination -z)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧ 0 < c + d * v ∧ e + f * v ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hu, hv, hw⟩ := hF'.self_of_nhds
  obtain ⟨u3, -, -, r0, -⟩ := rpow_thirds hu
  obtain ⟨v3, v2, -, t0, -⟩ := rpow_thirds hv
  have dU : HasDerivAt (fun v : ℝ => a + b * v) b t := by simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have dV : HasDerivAt (fun v : ℝ => c + d * v) d t := by simpa using ((hasDerivAt_id t).const_mul d).const_add c
  have dW : HasDerivAt (fun v : ℝ => e + f * v) f t := by simpa using ((hasDerivAt_id t).const_mul f).const_add e
  let Y : ℝ → ℝ := fun v => q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * ((c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹
  have hY := (cube_root_quotient_pow_three_and_hasDerivAt (q := q) dU dV rfl rfl hu hv).2
  have y1 : Y t ≠ 1 := fun z => near t hu hv hw (by change (Y t)^3 = 1; rw [z]; norm_num)
  refine ⟨fun v => q * (d * e + -1 * c * f)⁻¹ * (-1 * √3 * Real.arctan (1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹) + -1 * (3 * 2⁻¹ * Real.log (Y v - 1))) +
      q * (2 * (d * e + -1 * c * f))⁻¹ * Real.log (e + f * v) + -1 * q * (2 * (d * e + -1 * c * f))⁻¹ * Real.log (c + d * v), _,
    ((((hasDerivAt_cube_root_quotient y1).comp t hY).const_mul _).fun_add ((dW.log hw).const_mul _)).fun_add ((dV.log hv.ne').const_mul _), ?_, ?_⟩
  · rw [v2]
    have h := cube_root_quotient_linear_value (q := q) (b := b) (d := d) (f := f) (w := e + f * t) (ε := b * e + -1 * a * f) (δ := d * e + -1 * c * f)
      (ρ := a * d + -1 * b * c) (by rw [q3, mul_assoc, inv_mul_cancel₀ ε0, mul_one]) δ0 r0.ne' t0.ne' hw (fun z => ρ0 (by linear_combination -z)) (by rw [u3, v3]; ring) (by rw [u3, v3]; ring) (by ring)
      (r := (a + b * t) ^ (1 * 3⁻¹ : ℝ)) (t := (c + d * t) ^ (1 * 3⁻¹ : ℝ))
    rw [u3, v3] at h
    simp only [Y] at h ⊢
    rw [← h]
    ring
  · filter_upwards [hF'] with v ⟨hu, hv, hw⟩
    obtain ⟨-, -, -, r0, -⟩ := rpow_thirds hu
    obtain ⟨v3, -, -, t0, -⟩ := rpow_thirds hv
    have y1 : Y v - 1 ≠ 0 := sub_ne_zero.2 fun z => near v hu hv hw (by change (Y v)^3 = 1; rw [z]; norm_num)
    have s0 : √(3 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
    have l1 : q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) + -1 * (c + d * v) ^ (1 * 3⁻¹ : ℝ) = (Y v - 1) * (c + d * v) ^ (1 * 3⁻¹ : ℝ) := by
      simp only [Y]
      generalize (c + d * v) ^ (1 * 3⁻¹ : ℝ) = B at t0 ⊢
      field_simp
      ring
    have l2 : Real.log (q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) + -1 * (c + d * v) ^ (1 * 3⁻¹ : ℝ)) = Real.log (Y v - 1) + 1 * 3⁻¹ * Real.log (c + d * v) := by
      rw [l1, Real.log_mul y1 t0.ne', Real.log_rpow hv]
    have l3 : q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) + -1 * (c + d * v) ^ (1 * 3⁻¹ : ℝ) ≠ 0 := by rw [l1]; exact mul_ne_zero y1 t0.ne'
    have a1 : 1 * (√3)⁻¹ + 2 * q * (a + b * v) ^ (1 * 3⁻¹ : ℝ) * (√3 * (c + d * v) ^ (1 * 3⁻¹ : ℝ))⁻¹ = 1 * (√3)⁻¹ + 2 * Y v * (√3)⁻¹ := by simp only [Y]; field_simp
    have hv' := hv.ne'
    have t0' := t0.ne'
    refine ⟨?_, by rw [l2, a1]; simp only [mul_inv]; ring⟩
    repeat' apply And.intro
    all_goals first | assumption | positivity


/-- The list copy has the same integrand, conditions and antiderivative. -/
def rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm with
  id := "integration.rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm"
  conditions := rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.conditions
  result := rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.result
  description := "Three-linear cube-root antiderivative with real logarithms of absolute values" }

def rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = f = 1`, `c = 2`, `e = -1`, at `x = 0`. -/
theorem rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm.heads rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm .real :=
  rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAbsoluteValueForm_holds_real

end OSR.Rubi

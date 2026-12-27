module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import OSR.Toolkit.CubeRootQuadratic
import OSR.Toolkit.CubeRootQuotient
import OSR.Toolkit.LogAbs
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalize by `sqrt(b/a)` and replace both inverse hyperbolic tangents by logarithms of absolute values.
This homogeneous form includes `x = 0` and the points where the printed real inverse hyperbolic tangents are undefined. -/
def rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.app2 .root (.int 3) (.int 2))) (.pow (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2)))) (.int (-1)))))))) (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))))) (.pow (.app2 .add (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))))) (.int (-1))))))))) (.app2 .mul (.pow (.int 3) (.int (-1))) (.app1 .arctan (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))))) (.app2 .mul (.int (-1)) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int (-1))))))))
  description := "Quadratic cube-root antiderivative with homogeneous logarithms of absolute values" }

def rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = -3`, at `x = 0`. -/
theorem rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_03Rule025OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at hc hF ⊢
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
  obtain ⟨-, he, ⟨_, hk⟩, a0, _, _, d0⟩ := hc
  obtain ⟨B3, -, -, B0, -⟩ := rpow_thirds (show (0 : ℝ) < 2 by norm_num)
  let B : ℝ := (2 : ℝ) ^ (1 * 3⁻¹ : ℝ)
  change B ^ 3 = 2 at B3
  change 0 < B at B0
  generalize eA : a ^ (1 * 3⁻¹ : ℝ) = A at *
  generalize ek : √(b * a⁻¹) = k at *
  have k0 : 0 < k := ek ▸ Real.sqrt_pos.2 hk
  have k2 : k ^ 2 = b * a⁻¹ := ek ▸ Real.sq_sqrt hk.le
  have ka : k ^ 2 * a = b := by rw [k2, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let X (v : ℝ) := k * v
  let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  let N (v : ℝ) := √3 * (1 - B * S v)
  let D (v : ℝ) := 1 + B * S v
  have hQ (v : ℝ) : a + b * v ^ 2 = a * (1 + (X v) ^ 2) := by
    dsimp only [X]; linear_combination -v ^ 2 * ka
  have hJ (v : ℝ) : (c + d * v ^ 2) * k ^ 2 = d * ((X v) ^ 2 - 3) := by
    apply (mul_left_cancel₀ a0)
    dsimp only [X]
    linear_combination he + c * ka
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hQt, hJt⟩ := hF'.self_of_nhds
  have apos : 0 < a := by
    rw [hQ] at hQt
    exact pos_of_mul_pos_left hQt (by positivity)
  have A0 : 0 < A := by
    rw [← eA]
    exact Real.rpow_pos_of_pos apos _
  have Jne (v : ℝ) (h : c + d * v ^ 2 ≠ 0) : (X v) ^ 2 - 3 ≠ 0 := by
    intro z
    exact mul_ne_zero h (pow_ne_zero 2 k0.ne') (by rw [hJ v, z, mul_zero])
  obtain ⟨-, -, -, H⟩ := cube_root_one_add_sq_antiderivative B3 (Jne t hJt)
  have dX : HasDerivAt X k t := by simpa [X] using (hasDerivAt_id' t).const_mul k
  refine ⟨_, _, ((H.comp t dX).const_mul (k * (2 * B ^ 2 * A * d)⁻¹)), ?_, ?_⟩
  · have S0 : 0 < S (X t) := Real.rpow_pos_of_pos (by positivity) _
    have hsplit : (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * S (X t) := by
      rw [← eA, hQ, Real.mul_rpow apos.le (by positivity)]
    rw [hsplit]
    change 1 * (A * S (X t) * (c + d * t ^ 2))⁻¹ =
      k * (2 * B ^ 2 * A * d)⁻¹ * (2 * B ^ 2 / (S (X t) * ((X t) ^ 2 - 3)) * k)
    have hj := hJ t
    have hx := Jne t hJt
    generalize S (X t) = s at S0 ⊢
    generalize c + d * t ^ 2 = j at hJt hj ⊢
    generalize (X t) ^ 2 - 3 = w at hj hx ⊢
    field_simp [k0.ne', B0.ne', A0.ne', S0.ne', hJt, hx]
    linear_combination -hj
  · filter_upwards [hF'] with v ⟨_, hv⟩
    obtain ⟨h1, h2, h3, -⟩ := cube_root_one_add_sq_antiderivative B3 (Jne v hv)
    have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have bpos : 0 < (2 : ℝ) ^ (1 * 3⁻¹ : ℝ) := B0
    have an : A ≠ 0 := A0.ne'
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (simp only [neg_one_mul, ← sub_eq_add_neg];
          first | exact h1 | exact h2 | (simpa only [ne_eq, inv_eq_zero] using right_ne_zero_of_mul h1) | (simpa only [ne_eq, inv_eq_zero] using right_ne_zero_of_mul h2))
    · simp only [Function.comp_apply, B, X, sub_eq_add_neg, neg_one_mul, one_mul]

/-- Cancel the removable factors of `x` and use homogeneous logarithms of absolute values. -/
def rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.pow (.int 3) (.int (-1))))) (.app1 .arctan (.app2 .mul (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 3)) (.pow (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.int 2))) (.int (-1)))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.pow (.app2 .add (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .root (.int 3) (.int 2))) (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))))) (.int (-1)))))))))))
  description := "Normalized quadratic cube-root antiderivative with real logarithms of absolute values" }

def rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 9`, at `x = 0`. -/
theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at hc hF ⊢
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
  obtain ⟨-, he, ⟨_, hk⟩, a0, _, _, d0⟩ := hc
  generalize eA : a ^ (1 * 3⁻¹ : ℝ) = A at *
  generalize ek : √(b * a⁻¹) = k at *
  have k0 : 0 < k := ek ▸ Real.sqrt_pos.2 hk
  have k2 : k ^ 2 = b * a⁻¹ := ek ▸ Real.sq_sqrt hk.le
  have ka : k ^ 2 * a = b := by rw [k2, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let X (v : ℝ) := k * v
  let S (v : ℝ) := (1 + v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have hQ (v : ℝ) : a + b * v ^ 2 = a * (1 + (X v) ^ 2) := by
    dsimp only [X]; linear_combination -v ^ 2 * ka
  have hJ (v : ℝ) : (c + d * v ^ 2) * k ^ 2 = (d) * (9 + (X v) ^ 2) := by
    apply (mul_right_cancel₀ a0)
    dsimp only [X]
    linear_combination he + c * ka
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hQt, hJt⟩ := hF'.self_of_nhds
  have apos : 0 < a := pos_of_mul_pos_left (hQ t ▸ hQt) (by positivity)
  have A0 : 0 < A := eA ▸ Real.rpow_pos_of_pos apos _
  have hpos (v : ℝ) (hv : 0 < a + b * v ^ 2) : 0 < 1 + (X v) ^ 2 :=
    pos_of_mul_pos_right (hQ v ▸ hv) apos.le
  have hD (v : ℝ) (hv : c + d * v ^ 2 ≠ 0) : 9 + (X v) ^ 2 ≠ 0 := by
    intro z
    exact mul_ne_zero hv (pow_ne_zero 2 k0.ne') (by rw [hJ v, z, mul_zero])
  obtain ⟨-, -, H⟩ := cube_root_nine_add_sq_antiderivative (hpos t hQt)
  have dX : HasDerivAt X k t := by simpa [X] using (hasDerivAt_id' t).const_mul k
  refine ⟨_, _, ((H.comp t dX).const_mul (k * (12 * A * d)⁻¹)), ?_, ?_⟩
  · have S0 : 0 < S (X t) := Real.rpow_pos_of_pos (hpos t hQt) _
    have hsplit : (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * S (X t) := by
      rw [← eA, hQ, Real.mul_rpow apos.le (hpos t hQt).le]
    rw [hsplit]
    change 1 * (A * S (X t) * (c + d * t ^ 2))⁻¹ =
      k * (12 * A * d)⁻¹ * (12 / (S (X t) * (9 + (X t) ^ 2)) * k)
    have hj := hJ t
    have hx := hD t hJt
    generalize S (X t) = s at S0 ⊢
    generalize c + d * t ^ 2 = j at hJt hj ⊢
    generalize 9 + (X t) ^ 2 = w at hj hx ⊢
    field_simp [k0.ne', A0.ne', S0.ne', hJt, hx]
    linear_combination -hj
  · filter_upwards [hF'] with v ⟨hQv, _⟩
    obtain ⟨h0, h1, -⟩ := cube_root_nine_add_sq_antiderivative (hpos v hQv)
    have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hZ := hpos v hQv
    have hA := A0.ne'
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (simp only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg]
         first
         | simpa only [X, one_mul, neg_mul, sub_eq_add_neg] using h1
         | simpa only [X, one_mul, neg_mul, sub_eq_add_neg, ne_eq, inv_eq_zero] using right_ne_zero_of_mul h1)
    · simp only [Function.comp_apply, X, sub_eq_add_neg, neg_one_mul]

/-- Cancel the removable factors of `x`, use homogeneous logarithms, and correct the middle inverse function. -/
def rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  conditions := rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.int 12) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 3) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.pow (.app2 .add (.int 3) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.int (-1)))))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 3))) (.pow (.app2 .add (.app2 .mul (.int 3) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.int 2))) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 3)))) (.int (-1)))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 3) (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1)))) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.pow (.app2 .add (.app2 .add (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int 1)) (.int (-1)))))))))
  description := "Normalized quadratic cube-root antiderivative with real logarithms of absolute values" }

def rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = d = 1`, `b = -1`, `c = -9`, at `x = 0`. -/
theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.cons_append, List.nil_append] at hc hF ⊢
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
  obtain ⟨-, he, ⟨_, hkneg⟩, a0, _, _, d0, apos⟩ := hc
  have hk : 0 < -1 * b * a⁻¹ := by simpa only [neg_one_mul, neg_mul, one_mul] using neg_pos.2 hkneg
  generalize eA : a ^ (1 * 3⁻¹ : ℝ) = A at *
  generalize ek : √(-1 * b * a⁻¹) = k at *
  have k0 : 0 < k := ek ▸ Real.sqrt_pos.2 hk
  have k2 : k ^ 2 = -1 * b * a⁻¹ := ek ▸ Real.sq_sqrt hk.le
  have ka : k ^ 2 * a = -b := by rw [k2, mul_assoc, inv_mul_cancel₀ a0, mul_one]; ring
  let X (v : ℝ) := k * v
  let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have hQ (v : ℝ) : a + b * v ^ 2 = a * (1 - (X v) ^ 2) := by
    dsimp only [X]; linear_combination v ^ 2 * ka
  have hJ (v : ℝ) : (c + d * v ^ 2) * k ^ 2 = (-d) * (9 - (X v) ^ 2) := by
    apply (mul_right_cancel₀ a0)
    dsimp only [X]
    linear_combination -he + c * ka
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hQt, hJt⟩ := hF'.self_of_nhds
  have A0 : 0 < A := eA ▸ Real.rpow_pos_of_pos apos _
  have hpos (v : ℝ) (hv : 0 < a + b * v ^ 2) : 0 < 1 - (X v) ^ 2 :=
    pos_of_mul_pos_right (hQ v ▸ hv) apos.le
  have hD (v : ℝ) (hv : c + d * v ^ 2 ≠ 0) : 9 - (X v) ^ 2 ≠ 0 := by
    intro z
    exact mul_ne_zero hv (pow_ne_zero 2 k0.ne') (by rw [hJ v, z, mul_zero])
  obtain ⟨-, -, -, H⟩ := cube_root_nine_sub_sq_antiderivative (hpos t hQt)
  have dX : HasDerivAt X k t := by simpa [X] using (hasDerivAt_id' t).const_mul k
  refine ⟨_, _, ((H.comp t dX).const_mul (k * (12 * A * d)⁻¹)), ?_, ?_⟩
  · have S0 : 0 < S (X t) := Real.rpow_pos_of_pos (hpos t hQt) _
    have hsplit : (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * S (X t) := by
      rw [← eA, hQ, Real.mul_rpow apos.le (hpos t hQt).le]
    rw [hsplit]
    change 1 * (A * S (X t) * (c + d * t ^ 2))⁻¹ =
      k * (12 * A * d)⁻¹ * (-12 / (S (X t) * (9 - (X t) ^ 2)) * k)
    have hj := hJ t
    have hx := hD t hJt
    generalize S (X t) = s at S0 ⊢
    generalize c + d * t ^ 2 = j at hJt hj ⊢
    generalize 9 - (X t) ^ 2 = w at hj hx ⊢
    field_simp [k0.ne', A0.ne', S0.ne', hJt, hx]
    linear_combination hj
  · filter_upwards [hF'] with v ⟨hQv, _⟩
    obtain ⟨h0, h1, h2, -⟩ := cube_root_nine_sub_sq_antiderivative (hpos v hQv)
    have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hZ := hpos v hQv
    have hA := A0.ne'
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (simp only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg]
         first
         | exact h1
         | simpa only [X, one_mul] using h2
         | simpa only [X, one_mul] using h0.ne'
         | exact hZ
         | simpa only [ne_eq, inv_eq_zero] using right_ne_zero_of_mul h1
         | simpa only [X, one_mul, ne_eq, inv_eq_zero] using right_ne_zero_of_mul h2)
    · simp only [Function.comp_apply, X, sub_eq_add_neg, neg_one_mul]

/-- Replace the two inverse tangents by a smooth sum via the half-angle formula and use homogeneous logarithms. -/
def rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  conditions := rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.gt (.var "a") (.int 0)]
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.pow (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int 2))) (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .add (.app2 .mul (.pow (.app2 .root (.int 3) (.int 2)) (.int (-1))) (.app2 .mul (.int 2) (.app1 .arctan (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.pow (.app2 .add (.app2 .root (.app2 .add (.pow (.app2 .add (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.app2 .add (.int 2) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))))) (.int 2))) (.int 2)) (.app2 .add (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.int 3) (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))))))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.int 3) (.int (-1))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.int (-1)))))))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x"))) (.pow (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")))) (.int (-1)))))))))
  description := "Quadratic cube-root antiderivative without removable inverse-tangent singularities" }

def rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = d = 1`, `b = -1`, `c = 3`, at `x = 0`. -/
theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.cons_append, List.nil_append] at hc hF ⊢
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
  obtain ⟨-, he, ⟨_, hkneg⟩, a0, _, _, d0, apos⟩ := hc
  have hk : 0 < -1 * b * a⁻¹ := by simpa only [neg_one_mul, neg_mul, one_mul] using neg_pos.2 hkneg
  let B : ℝ := (2 : ℝ) ^ (1 * 3⁻¹ : ℝ)
  obtain ⟨B3, -, -, B0, -⟩ := rpow_thirds (show (0 : ℝ) < 2 by norm_num)
  change B ^ 3 = 2 at B3
  change 0 < B at B0
  generalize eA : a ^ (1 * 3⁻¹ : ℝ) = A at *
  generalize ek : √(-1 * b * a⁻¹) = k at *
  have k0 : 0 < k := ek ▸ Real.sqrt_pos.2 hk
  have k2 : k ^ 2 = -1 * b * a⁻¹ := ek ▸ Real.sq_sqrt hk.le
  have ka : k ^ 2 * a = -b := by rw [k2, mul_assoc, inv_mul_cancel₀ a0, mul_one]; ring
  let X (v : ℝ) := k * v
  let S (v : ℝ) := (1 - v ^ 2) ^ (1 * 3⁻¹ : ℝ)
  have hQ (v : ℝ) : a + b * v ^ 2 = a * (1 - (X v) ^ 2) := by
    dsimp only [X]; linear_combination v ^ 2 * ka
  have hJ (v : ℝ) : (c + d * v ^ 2) * k ^ 2 = d * ((X v) ^ 2 + 3) := by
    apply (mul_right_cancel₀ a0)
    dsimp only [X]
    linear_combination -he + c * ka
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    tauto
  obtain ⟨hQt, hJt⟩ := hF'.self_of_nhds
  have A0 : 0 < A := eA ▸ Real.rpow_pos_of_pos apos _
  have hpos (v : ℝ) (hv : 0 < a + b * v ^ 2) : 0 < 1 - (X v) ^ 2 :=
    pos_of_mul_pos_right (hQ v ▸ hv) apos.le
  obtain ⟨-, -, -, H⟩ := cube_root_one_sub_sq_antiderivative B3 (hpos t hQt)
  have dX : HasDerivAt X k t := by simpa [X] using (hasDerivAt_id' t).const_mul k
  refine ⟨_, _, ((H.comp t dX).const_mul (k * (2 * B ^ 2 * A * d)⁻¹)), ?_, ?_⟩
  · have S0 : 0 < S (X t) := Real.rpow_pos_of_pos (hpos t hQt) _
    have hsplit : (a + b * t ^ 2) ^ (1 * 3⁻¹ : ℝ) = A * S (X t) := by
      rw [← eA, hQ, Real.mul_rpow apos.le (hpos t hQt).le]
    rw [hsplit]
    change 1 * (A * S (X t) * (c + d * t ^ 2))⁻¹ =
      k * (2 * B ^ 2 * A * d)⁻¹ * (2 * B ^ 2 / (S (X t) * ((X t) ^ 2 + 3)) * k)
    have hj := hJ t
    have hx : (X t) ^ 2 + 3 ≠ 0 := by positivity
    generalize S (X t) = s at S0 ⊢
    generalize c + d * t ^ 2 = j at hJt hj ⊢
    generalize (X t) ^ 2 + 3 = w at hj hx ⊢
    field_simp [k0.ne', B0.ne', A0.ne', S0.ne', hJt, hx]
    linear_combination -hj
  · filter_upwards [hF'] with v ⟨hQv, _⟩
    obtain ⟨h0, h1, h2, -⟩ := cube_root_one_sub_sq_antiderivative B3 (hpos v hQv)
    have r3 : √(3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hZ := hpos v hQv
    have hA := A0.ne'
    have hB : 0 < (2 : ℝ) ^ (1 * 3⁻¹ : ℝ) := B0
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | positivity |
        (simp only [one_mul, neg_one_mul, neg_mul, ← sub_eq_add_neg]
         first
         | exact h1
         | simpa only [X, B, one_mul] using h2
         | simpa only [X, B, one_mul, sub_eq_add_neg, neg_one_mul] using h0.ne'
         | exact hZ
         | simpa only [ne_eq, inv_eq_zero] using right_ne_zero_of_mul h1
         | simpa only [X, B, one_mul, ne_eq, inv_eq_zero] using right_ne_zero_of_mul h2)
    · simp only [Function.comp_apply, X, B, sub_eq_add_neg, neg_one_mul]


end OSR.Rubi

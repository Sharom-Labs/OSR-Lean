module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! The real cube roots of the absolute values of the two affine factors. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem discriminant_nonneg_of_cube_factor_condition {a b c d e : ℝ} (he : e ≠ 0)
    (h : c ^ 2 * d ^ 2 + -1 * b * c * d * e + -1 * 2 * b ^ 2 * e ^ 2 + 9 * a * c * e ^ 2 = 0) : 0 ≤ b ^ 2 + -1 * 4 * a * c := by
  have eq : b ^ 2 + -1 * 4 * a * c = ((b * e - 2 * c * d) * (3 * e)⁻¹) ^ 2 := by
    field_simp
    linear_combination -4 * h
  rw [eq]
  positivity

/-- Take absolute values of the affine factors; the original coefficient equality ensures the discriminant is nonnegative. -/
def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting with
  id := rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  description := "Real quadratic cube-root factors with absolute bases" }

def rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = 1`, `d = 0`, at `x = 1`. -/
theorem rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm, rubi01_02_01_02Rule085OneOverProductOfLinearAndCubeRootOfQuadraticRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [one_mul, inv_three_int_or_iff] at hc ⊢
  have hThird : ¬ ∃ k : ℤ, (3⁻¹ : ℝ) = k := fun h =>
    (inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl (h.imp fun _ hk => ⟨hk, trivial⟩))
  simp only [hThird, and_false, or_false] at ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ⊢
  obtain ⟨hz, he, _, _, hc⟩ := hc
  have hD := discriminant_nonneg_of_cube_factor_condition he hz
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  refine ⟨|4 * c| ^ (3⁻¹ : ℝ), .of_forall fun x hF => ?_⟩
  have pR : 0 < a + b * x + c * x ^ 2 := hF.1
  let U := b + q + 2 * c * x
  let V := b + -1 * q + 2 * c * x
  let W := a + b * x + c * x ^ 2
  have fac : U * V = 4 * c * W := by rw [mul_comm]; exact quadratic_discriminant_factors hq x
  have fac0 : U * V ≠ 0 := by rw [fac]; exact mul_ne_zero (mul_ne_zero (by norm_num) hc) pR.ne'
  have p1 := abs_pos.mpr (left_ne_zero_of_mul fac0)
  have p2 := abs_pos.mpr (right_ne_zero_of_mul fac0)
  have r1 := (Real.rpow_pos_of_pos p1 (3⁻¹ : ℝ)).ne'
  have r2 := (Real.rpow_pos_of_pos p2 (3⁻¹ : ℝ)).ne'
  have rW : W ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos pR _).ne'
  have d0 : d + e * x ≠ 0 := left_ne_zero_of_mul hF.2
  have hK : |U| ^ (3⁻¹ : ℝ) * |V| ^ (3⁻¹ : ℝ) * (W ^ (3⁻¹ : ℝ))⁻¹ = |4 * c| ^ (3⁻¹ : ℝ) := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, fac, abs_mul, abs_of_pos (show 0 < W from pR),
      Real.mul_rpow (abs_nonneg _) (show 0 ≤ W from pR.le), mul_assoc, mul_inv_cancel₀ rW, mul_one]
  refine ⟨?_, ?_, hK, ?_⟩
  · exact ⟨⟨⟨hD, p1⟩, ⟨hD, p2⟩⟩, mul_ne_zero (mul_ne_zero d0 r1) r2⟩
  · exact ⟨⟨⟨hD, p1⟩, ⟨hD, p2⟩⟩, pR, rW⟩
  · rw [← hK]
    generalize |U| ^ (3⁻¹ : ℝ) = A at *
    generalize |V| ^ (3⁻¹ : ℝ) = B at *
    generalize W ^ (3⁻¹ : ℝ) = C at *
    field_simp

/-- Take absolute values of the affine factors; the original coefficient equality ensures the discriminant is nonnegative. -/
def rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting with
  id := rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting.id ++ "AbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.int (-1)))))]
  description := "Real quadratic cube-root factors with absolute bases" }

def rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = 1`, `d = 0`, at `x = 1`. -/
theorem rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewritingAbsoluteValueForm, rubi01_02_01_02UnreleasedRule134OneOverProductOfLinearAndCubeRootOfQuadraticRewriting] at hc ⊢
  read_real at hc ⊢
  simp only [one_mul, inv_three_int_or_iff] at hc ⊢
  have hThird : ¬ ∃ k : ℤ, (3⁻¹ : ℝ) = k := fun h =>
    (inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl (h.imp fun _ hk => ⟨hk, trivial⟩))
  simp only [hThird, and_false, or_false] at ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at hc ⊢
  obtain ⟨_, hz, he, _, _, hc⟩ := hc
  have hD := discriminant_nonneg_of_cube_factor_condition he hz
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  refine ⟨|4 * c| ^ (3⁻¹ : ℝ), .of_forall fun x hF => ?_⟩
  have pR : 0 < a + b * x + c * x ^ 2 := hF.1
  let U := b + q + 2 * c * x
  let V := b + -1 * q + 2 * c * x
  let W := a + b * x + c * x ^ 2
  have fac : U * V = 4 * c * W := by rw [mul_comm]; exact quadratic_discriminant_factors hq x
  have fac0 : U * V ≠ 0 := by rw [fac]; exact mul_ne_zero (mul_ne_zero (by norm_num) hc) pR.ne'
  have p1 := abs_pos.mpr (left_ne_zero_of_mul fac0)
  have p2 := abs_pos.mpr (right_ne_zero_of_mul fac0)
  have r1 := (Real.rpow_pos_of_pos p1 (3⁻¹ : ℝ)).ne'
  have r2 := (Real.rpow_pos_of_pos p2 (3⁻¹ : ℝ)).ne'
  have rW : W ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos pR _).ne'
  have d0 : d + e * x ≠ 0 := left_ne_zero_of_mul hF.2
  have hK : |U| ^ (3⁻¹ : ℝ) * |V| ^ (3⁻¹ : ℝ) * (W ^ (3⁻¹ : ℝ))⁻¹ = |4 * c| ^ (3⁻¹ : ℝ) := by
    rw [← Real.mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul, fac, abs_mul, abs_of_pos (show 0 < W from pR),
      Real.mul_rpow (abs_nonneg _) (show 0 ≤ W from pR.le), mul_assoc, mul_inv_cancel₀ rW, mul_one]
  refine ⟨?_, ?_, hK, ?_⟩
  · exact ⟨⟨⟨hD, p1⟩, ⟨hD, p2⟩⟩, mul_ne_zero (mul_ne_zero d0 r1) r2⟩
  · exact ⟨⟨⟨hD, p1⟩, ⟨hD, p2⟩⟩, pR, rW⟩
  · rw [← hK]
    generalize |U| ^ (3⁻¹ : ℝ) = A at *
    generalize |V| ^ (3⁻¹ : ℝ) = B at *
    generalize W ^ (3⁻¹ : ℝ) = C at *
    field_simp

end OSR.Rubi

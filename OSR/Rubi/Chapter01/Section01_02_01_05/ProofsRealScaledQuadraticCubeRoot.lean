module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the absolute value of the scaled quadratic under the real cube-root power. -/
def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting with
  id := rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting.conditions ++ [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  result := (.app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.var "a")) (.app2 .mul (.app2 .mul (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (.var "x"))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (.pow (.var "x") (.int 2))))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))) (.int (-1)))))]
  description := "Real scaled quadratic cube root with an absolute base" }

def rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 2/9`, `b = c = e = f = h = 1`, `d = 1/3`, `g = 0`, at `x = 1`. -/
theorem rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewritingAbsoluteValueForm, rubi01_02_01_05Rule054LinearOverProductOfCubeRootOfQuadraticAndQuadraticRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [one_mul, inv_three_int_or_iff] at hc ⊢
  have hThird : ¬ ∃ k : ℤ, (3⁻¹ : ℝ) = k := fun h =>
    (inv_three_int_or_iff (Q := fun _ => True) (p := False)).1 (.inl (h.imp fun _ hk => ⟨hk, trivial⟩))
  simp only [hThird, and_false, or_false] at ⊢
  generalize env "g" = g, env "h" = h, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  have hD : b ^ 2 + -1 * 4 * a * c ≠ 0 := by assumption
  generalize hk : -1 * c * (b ^ 2 + -1 * 4 * a * c)⁻¹ = k at *
  have hk0 : k ≠ 0 := hk ▸ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr one_ne_zero) hc0) (inv_ne_zero hD)
  have fa (v : ℝ) : k * a + b * k * v + c * k * v ^ 2 = k * (a + b * v + c * v ^ 2) := by ring
  simp only [fa]
  refine ⟨|k| ^ (3⁻¹ : ℝ), .of_forall fun x hF => ?_⟩
  let W := a + b * x + c * x ^ 2
  have pR : 0 < W := hF.1
  have z0 : d + e * x + f * x ^ 2 ≠ 0 := right_ne_zero_of_mul hF.2
  have rW : W ^ (3⁻¹ : ℝ) ≠ 0 := (Real.rpow_pos_of_pos pR _).ne'
  have pK := abs_pos.mpr (mul_ne_zero hk0 pR.ne')
  have rK := (Real.rpow_pos_of_pos pK (3⁻¹ : ℝ)).ne'
  have hK : |k * W| ^ (3⁻¹ : ℝ) * (W ^ (3⁻¹ : ℝ))⁻¹ = |k| ^ (3⁻¹ : ℝ) := by
    rw [abs_mul, abs_of_pos pR, Real.mul_rpow (abs_nonneg _) pR.le, mul_assoc, mul_inv_cancel₀ rW, mul_one]
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact mul_ne_zero rK z0
  · repeat' apply And.intro
    all_goals assumption
  · rw [← hK]
    generalize |k * W| ^ (3⁻¹ : ℝ) = A at *
    generalize W ^ (3⁻¹ : ℝ) = B at *
    field_simp

end OSR.Rubi

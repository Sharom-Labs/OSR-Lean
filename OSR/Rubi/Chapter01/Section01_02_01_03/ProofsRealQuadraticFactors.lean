module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Factor a quadratic under a real square root using opposite signs of its discriminant root. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Take absolute values of the new affine radicands; the discriminant root must exist. -/
def rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting with
  id := rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .root (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2))) (.int (-1)))))]
  description := "Opposite real quadratic factors with absolute radicands" }

def rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = c = d = e = f = g = 1`, at `x = 2`. -/
theorem rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewritingAbsoluteValueForm, rubi01_02_01_03Rule102OneOverProductOfLinearAndSqrtLinearAndSqrtQuadraticRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at hc ⊢
  casesm* _ ∧ _
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  refine ⟨√|4 * c|, .of_forall fun x hF => ?_⟩
  have hR : √(a + b * x + c * x ^ 2) ≠ 0 := right_ne_zero_of_mul hF.2
  have hS : √(f + g * x) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hF.2)
  have d0 : d + e * x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hF.2)
  have pR := Real.sqrt_ne_zero'.1 hR
  have pS := (Real.sqrt_ne_zero'.1 hS).le
  have fac := quadratic_discriminant_factors hq x
  have fac0 : (b + -1 * q + 2 * c * x) * (b + q + 2 * c * x) ≠ 0 := by
    rw [fac]
    exact mul_ne_zero (mul_ne_zero (by norm_num) c0) pR.ne'
  have r1 := Real.sqrt_ne_zero'.2 (abs_pos.mpr (left_ne_zero_of_mul fac0))
  have r2 := Real.sqrt_ne_zero'.2 (abs_pos.mpr (right_ne_zero_of_mul fac0))
  have hK : √|b + -1 * q + 2 * c * x| * √|b + q + 2 * c * x| * (√(a + b * x + c * x ^ 2))⁻¹ = √|4 * c| := by
    rw [← Real.sqrt_mul (abs_nonneg _), ← abs_mul, fac, abs_mul, abs_of_pos pR, Real.sqrt_mul (abs_nonneg _), mul_assoc, mul_inv_cancel₀ hR, mul_one]
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact mul_ne_zero (mul_ne_zero (mul_ne_zero d0 hS) r1) r2
  · repeat' apply And.intro
    all_goals first | assumption | exact pR.le
  · rw [← hK]
    generalize √|b + -1 * q + 2 * c * x| = A at *
    generalize √|b + q + 2 * c * x| = B at *
    generalize √(a + b * x + c * x ^ 2) = R at *
    generalize √(f + g * x) = S at *
    field_simp

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04.StatedRules001To041
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Factor the first quadratic under a real square root. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Take absolute values of the two new affine radicands, retaining the discriminant root. -/
def rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting with
  id := rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  description := "Real quadratic factors with absolute radicands" }

def rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = f = -1`, at `x = 0`, with `e = 1`. -/
theorem rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm, rubi01_02_01_04Rule036OneOverTwoSqrtsOfQuadraticRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  have bq := (quartic_unit_factors a0 c0 hq).2.1
  refine ⟨√|2 * (b + q)|, .of_forall fun x hF => ?_⟩
  have hR : √(a + b * x + c * x ^ 2) ≠ 0 := left_ne_zero_of_mul hF.2
  have ⟨p1, p2, hK⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hq bq (Real.sqrt_ne_zero'.1 hR)
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have s0 : √(d + e * x + f * x ^ 2) ≠ 0 := right_ne_zero_of_mul hF.2
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact (Real.sqrt_ne_zero'.1 hR).le | exact (Real.sqrt_ne_zero'.1 s0).le | exact mul_ne_zero (mul_ne_zero r1 r2) s0
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact (Real.sqrt_ne_zero'.1 hR).le | exact (Real.sqrt_ne_zero'.1 s0).le | exact mul_ne_zero (mul_ne_zero r1 r2) s0
  · rw [← hK]
    generalize √|b + q + 2 * c * x| = A at *
    generalize √|2 * a + (b + q) * x| = B at *
    generalize √(a + b * x + c * x ^ 2) = C at *
    generalize √(d + e * x + f * x ^ 2) = D at *
    field_simp

/-- Take absolute values of the two new affine radicands, retaining the discriminant root. -/
def rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting with
  id := rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))))]
  description := "Real quadratic factors with absolute radicands" }

def rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = f = -1`, at `x = 0`. -/
theorem rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm, rubi01_02_01_04Rule037OneOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hq := Real.sq_sqrt hD
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  have bq := (quartic_unit_factors a0 c0 hq).2.1
  refine ⟨√|2 * (b + q)|, .of_forall fun x hF => ?_⟩
  have hR : √(a + b * x + c * x ^ 2) ≠ 0 := left_ne_zero_of_mul hF.2
  have ⟨p1, p2, hK⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hq bq (Real.sqrt_ne_zero'.1 hR)
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have s0 : √(d + f * x ^ 2) ≠ 0 := right_ne_zero_of_mul hF.2
  refine ⟨?_, ?_, hK, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact (Real.sqrt_ne_zero'.1 hR).le | exact (Real.sqrt_ne_zero'.1 s0).le | exact mul_ne_zero (mul_ne_zero r1 r2) s0
  · repeat' apply And.intro
    all_goals first | assumption | trivial | exact abs_nonneg _ | exact (Real.sqrt_ne_zero'.1 hR).le | exact (Real.sqrt_ne_zero'.1 s0).le | exact mul_ne_zero (mul_ne_zero r1 r2) s0
  · rw [← hK]
    generalize √|b + q + 2 * c * x| = A at *
    generalize √|2 * a + (b + q) * x| = B at *
    generalize √(a + b * x + c * x ^ 2) = C at *
    generalize √(d + f * x ^ 2) = D at *
    field_simp

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LinearFactorsOfQuadratic
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! Factor two quadratics under real square roots. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Take absolute values of the four new affine radicands, retaining both discriminant roots. -/
def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting with
  id := rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x")))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.pow (.var "e") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "d")) (.var "f"))) (.int 2))) (.var "x")))) (.int 2))) (.int (-1)))))]
  description := "Two real quadratic factorizations with absolute radicands" }

def rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = g = h = 1`, `c = f = -1`, at `x = 0`, with `e = 1`. -/
theorem rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewritingAbsoluteValueForm, rubi01_02_01_05Rule051LinearOverTwoSqrtsOfQuadraticRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have f0 : f ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hD2 : 0 ≤ e ^ 2 + -1 * 4 * d * f := by assumption
  have hq := Real.sq_sqrt hD
  have hs' := Real.sq_sqrt hD2
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  generalize √(e ^ 2 + -1 * 4 * d * f) = s at *
  have hs : s ^ 2 = (e : ℝ) ^ 2 + -1 * 4 * d * f := by exact hs'
  have bq := (quartic_unit_factors a0 c0 hq).2.1
  have es := (quartic_unit_factors d0 f0 hs).2.1
  refine ⟨√|2 * (b + q)| * √|2 * (e + s)|, .of_forall fun x hF => ?_⟩
  have hR : √(a + b * x + c * x ^ 2) ≠ 0 := left_ne_zero_of_mul hF.2
  have hS : √(d + e * x + f * x ^ 2) ≠ 0 := right_ne_zero_of_mul hF.2
  have pR : 0 ≤ a + b * x + c * x ^ 2 := (Real.sqrt_ne_zero'.1 hR).le
  have pS := (Real.sqrt_ne_zero'.1 hS).le
  have ⟨p1, p2, hK⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hq bq (Real.sqrt_ne_zero'.1 hR)
  have ⟨p3, p4, hL⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hs es (x := x)
    (Real.sqrt_ne_zero'.1 hS)
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have r3 := (Real.sqrt_pos.2 p3).ne'
  have r4 := (Real.sqrt_pos.2 p4).ne'
  have rAll := mul_ne_zero (mul_ne_zero (mul_ne_zero r1 r2) r3) r4
  generalize √|b + q + 2 * c * x| = A at *
  generalize √|2 * a + (b + q) * x| = B at *
  generalize √|e + s + 2 * f * x| = C at *
  generalize √|2 * d + (e + s) * x| = D at *
  generalize √(a + b * x + c * x ^ 2) = R at *
  generalize √(d + e * x + f * x ^ 2) = S at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption
  · repeat' apply And.intro
    all_goals first | assumption | exact mul_ne_zero hR hS
  · rw [← hK, ← hL]
    simp only [mul_inv]
    ring
  · rw [← hK, ← hL]
    field_simp

/-- Take absolute values of the four new affine radicands, retaining both discriminant roots. -/
def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm : CalculusRule := { rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting with
  id := rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.id ++ "AbsoluteValueForm"
  conditions := rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting.conditions ++ [.defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)), .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x")))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))) (.int 2)) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "a")) (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2))) (.app2 .root (.app1 .abs (.app2 .add (.app2 .mul (.int 2) (.var "d")) (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-4)) (.var "d")) (.var "f")) (.int 2)) (.var "x")))) (.int 2))) (.int (-1)))))]
  description := "Two real quadratic factorizations with absolute radicands" }

def rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = g = h = 1`, `c = f = -1`, at `x = 0`. -/
theorem rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewritingAbsoluteValueForm, rubi01_02_01_05Rule052LinearOverProductOfSqrtQuadraticAndSqrtQuadraticBinomialRewriting, List.cons_append, List.nil_append] at hc ⊢
  read_real at hc ⊢
  simp only [show ∀ z : ℝ, z ^ (2 : ℝ) = z ^ (2 : ℕ) from fun z => Real.rpow_natCast z 2] at hc ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g, env "h" = h at hc ⊢
  casesm* _ ∧ _
  have a0 : a ≠ 0 := by assumption
  have c0 : c ≠ 0 := by assumption
  have d0 : d ≠ 0 := by assumption
  have f0 : f ≠ 0 := by assumption
  have hD : 0 ≤ b ^ 2 + -1 * 4 * a * c := by assumption
  have hD2 : 0 ≤ -4 * d * f := by linarith [show 0 ≤ -4 * d * f by assumption]
  have hq := Real.sq_sqrt hD
  have hs' := Real.sq_sqrt hD2
  generalize √(b ^ 2 + -1 * 4 * a * c) = q at *
  generalize √(-4 * d * f) = s at *
  have hs : s ^ 2 = (0 : ℝ) ^ 2 + -1 * 4 * d * f := by linear_combination hs'
  have bq := (quartic_unit_factors a0 c0 hq).2.1
  have es := (quartic_unit_factors d0 f0 hs).2.1
  refine ⟨√|2 * (b + q)| * √|2 * (s)|, .of_forall fun x hF => ?_⟩
  have hR : √(a + b * x + c * x ^ 2) ≠ 0 := left_ne_zero_of_mul hF.2
  have hS : √(d + f * x ^ 2) ≠ 0 := right_ne_zero_of_mul hF.2
  have pR : 0 ≤ a + b * x + c * x ^ 2 := (Real.sqrt_ne_zero'.1 hR).le
  have pS := (Real.sqrt_ne_zero'.1 hS).le
  have ⟨p1, p2, hK⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hq bq (Real.sqrt_ne_zero'.1 hR)
  have ⟨p3, p4, hL⟩ := sqrt_abs_affine_factors_div_sqrt_quadratic hs es (x := x)
    (by simpa only [zero_mul, add_zero] using Real.sqrt_ne_zero'.1 hS)
  simp only [zero_add, zero_mul, add_zero] at p3 p4 hL
  have r1 := (Real.sqrt_pos.2 p1).ne'
  have r2 := (Real.sqrt_pos.2 p2).ne'
  have r3 := (Real.sqrt_pos.2 p3).ne'
  have r4 := (Real.sqrt_pos.2 p4).ne'
  have rAll := mul_ne_zero (mul_ne_zero (mul_ne_zero r1 r2) r3) r4
  generalize √|b + q + 2 * c * x| = A at *
  generalize √|2 * a + (b + q) * x| = B at *
  generalize √|s + 2 * f * x| = C at *
  generalize √|2 * d + (s) * x| = D at *
  generalize √(a + b * x + c * x ^ 2) = R at *
  generalize √(d + f * x ^ 2) = S at *
  refine ⟨?_, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption
  · repeat' apply And.intro
    all_goals first | assumption | exact mul_ne_zero hR hS
  · rw [← hK, ← hL]
    simp only [mul_inv]
    ring
  · rw [← hK, ← hL]
    field_simp

end OSR.Rubi

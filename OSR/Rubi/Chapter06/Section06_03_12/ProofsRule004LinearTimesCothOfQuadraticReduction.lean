module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_03_12.StatedRules003To004
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_03_12.ProofsRules003To004OfLinearByReduction
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.3.12: `(d + e x) coth(a + b x + c x²)` over ℝ, with `ln|sinh(…)|` in the result -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `ln|sinh(a + b x + c x²)|` in place of `ln(sinh(a + b x + c x²))`: it has a value for both signs of `sinh`. -/
def rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm : CalculusRule := {rubi06_03_12Rule004LinearTimesCothOfQuadraticReduction with
  id := rubi06_03_12Rule004LinearTimesCothOfQuadraticReduction.id ++ "AbsoluteValueForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "e") (.app1 .ln (.app1 .abs (.app1 .sinh (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))))))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.pow (.app2 .mul (.int 2) (.var "c")) (.int (-1)))) (.var "I1")))
  conditions := [.ne (.var "c") (.int 0)]
  offCutComplex := []}

noncomputable def rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm.heads : List HeadSemantics := []

theorem rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm.heads rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm.heads], fun E _ env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have fc := TrigAndExpLaws.realWithHeads E
  simp [rubi06_03_12Rule004LinearTimesCothOfQuadraticReductionAbsoluteValueForm, rubi06_03_12Rule004LinearTimesCothOfQuadraticReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one, ln_abs_real,
    abs_defined_real, ln_defined_abs_real] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  have hs : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (a + b * v + c * v ^ 2) ≠ 0 :=
    hF.mono fun v h => fc.coth_ne _ h
  refine ⟨hF, fun Φ hΦ => ⟨⟨⟨.of_forall fun _ => fc.sinh_def _, hs⟩, .inl hcs⟩, ?_⟩⟩
  have h0 := hs.self_of_nhds
  have hX := hasDerivAt_fun_comp (f := fun v => (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (a + b * v + c * v ^ 2))
    (Real.hasDerivAt_log h0) (hasDerivAt_fun_comp (f := fun v => a + b * v + c * v ^ 2) (fc.sinh _) (Section06_03_12.hasDerivAt_quadratic a b c t))
  refine (((hX.const_mul e).mul_const _).fun_add (hΦ.const_mul _)).congr_deriv ?_
  simp only [fc.coth_eq]
  clear hX hΦ hs hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).fn .cosh (a + b * t + c * t ^ 2) = C at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).fn .sinh (a + b * t + c * t ^ 2) = Z at *
  field_simp
  ring

end

end OSR.Rubi

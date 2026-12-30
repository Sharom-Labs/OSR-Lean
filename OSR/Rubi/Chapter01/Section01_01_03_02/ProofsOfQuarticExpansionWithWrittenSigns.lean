module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.FractionalPower.PrincipalValues.RulesWithConstantsOffCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# The written signs force the quartic expansion's constant root to be positive

The release uses `a < 0 < b`. In both domains `-b/a` is a positive real
number, so its square root does not vanish. Over ℂ this also places the
constant radicand off the cut without changing the written signs by rotation.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The release expansion on its written sign pattern. -/
def rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted : CalculusRule :=
  {rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion with
    id := rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:48"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.int (-1)))) (.var "I2"))))
    conditions := [.gt (.int 0) (.var "a"), .gt (.var "b") (.int 0)] }

local notation "quartic" => rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted

private def quarticRadicand : Expr :=
  .app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))

private theorem real_quotient_pos {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    0 < -1 * b * a⁻¹ := by
  simpa [div_eq_mul_inv] using div_pos_of_neg_of_neg (neg_neg_of_pos hb) ha

private theorem complex_quotient_slitPlane {a b : ℂ} (ha : FieldInterpretation.complex.lt a 0)
    (hb : FieldInterpretation.complex.lt 0 b) : -1 * b * a⁻¹ ∈ Complex.slitPlane := by
  have ha' : a.re < 0 := by simpa using ha.2.2
  have hb' : 0 < b.re := by simpa using hb.2.2
  have ea : a = (a.re : ℂ) := Complex.ext (by simp) (by simpa using ha.1)
  have eb : b = (b.re : ℂ) := Complex.ext (by simp) (by simpa using hb.2.1)
  convert Complex.ofReal_mem_slitPlane.2 (real_quotient_pos ha' hb') using 1
  push_cast
  rw [← ea, ← eb]

private def quarticFormula : CalculusRule :=
  {rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted with conditions := rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion.conditions}

private theorem quartic_formula_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" quarticFormula.conditions quarticFormula.body quarticFormula.result quarticFormula.integrals := by
  refine L.reduction_holds (derivative% quarticFormula) rfl (by decide) fun env hc x hF => ?_
  simp only [quarticFormula, rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted, rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true,
    Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b at *
  obtain ⟨⟨H1, H2⟩, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hn1 := L.ne_zero_of_root_ne_zero H4 H5
  refine ⟨⟨⟨H4, H5⟩, ⟨H1, H2⟩, H4, H5⟩, ⟨⟨⟨⟨H1, H2⟩, H3⟩, ⟨H1, H2⟩, H3⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
  generalize I.root (-1 * b * a⁻¹) 2 = X1 at *
  generalize I.root (a + b * x ^ 4) 2 = X2 at *
  field_simp
  ring
private theorem written_quartic_real : (quartic).HoldsForAllExponents .real := by
  intro env hc
  have ha := (hc (.gt (.int 0) (.var "a")) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have hb := (hc (.gt (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have ha' : env "a" < 0 := by simpa [evalWithPowers, FieldInterpretation.real] using ha
  have hb' : 0 < env "b" := by simpa [evalWithPowers, FieldInterpretation.real] using hb
  have hpos := real_quotient_pos ha' hb'
  apply quartic_formula_of_laws InterpretationLaws.real env
  intro c hm
  simp only [quarticFormula, rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    intValue?_eq_some_iff, ha'.ne, PowerDerivativeLaws.real.pow_neg_one]
  exact ⟨by linarith, (Real.sqrt_pos.2 (by simpa using hpos)).ne'⟩

private theorem written_quartic_off_cuts : (quartic).HoldsOffAllCuts .complex := by
  intro env hc
  have ha := (hc (.gt (.int 0) (.var "a")) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have hb := (hc (.gt (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have ha' : FieldInterpretation.complex.lt (env "a") 0 := by simpa [evalWithPowers] using ha
  have hb' : FieldInterpretation.complex.lt 0 (env "b") := by simpa [evalWithPowers] using hb
  have hcut := complex_quotient_slitPlane ha' hb'
  have ha0 : env "a" ≠ 0 := by
    intro h
    rw [h] at ha'
    exact (lt_irrefl (0 : ℝ)) ha'.2.2
  apply quartic_formula_of_laws InterpretationLaws.complex env
  intro c hm
  simp only [quarticFormula, rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    intValue?_eq_some_iff, ha0, PowerDerivativeLaws.complex.pow_neg_one]
  exact ⟨Or.inl (by simpa using hcut), by simpa [complex_sqrt_eq_zero] using Complex.slitPlane_ne_zero hcut⟩

theorem rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted_holds_real :
    (quartic).HoldsForAllExponents .real := written_quartic_real

theorem rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted_holds_complex :
    (quartic).HoldsForAllExponents .complex := by
  apply holdsForAllExponents_of_constants_off_cut [quarticRadicand] (quartic).conditions written_quartic_off_cuts (by decide)
  intro E env hc q hq
  simp only [List.mem_singleton] at hq
  subst q
  have ha := (hc (.gt (.int 0) (.var "a")) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have hb := (hc (.gt (.var "b") (.int 0)) (by simp [rubi01_01_03_02Rule048XSquaredOverSqrtQuarticBinomialExpansionAsPrinted])).2.2
  have ha' : FieldInterpretation.complex.lt (env "a") 0 := by
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using ha
  have hb' : FieldInterpretation.complex.lt 0 (env "b") := by
    simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hb
  left
  simpa [quarticRadicand, evalWithPowers, PowerDerivativeLaws.complex.pow_neg_one, PowerExtension.complexWithHeads, Complex.cpow_neg_one] using complex_quotient_slitPlane ha' hb'

end OSR.Rubi

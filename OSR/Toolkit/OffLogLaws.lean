module

public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.PowerSubstitution
public import OSR.Toolkit.ReductionScale
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# What the generic proofs use, in `offLog`

These laws say nothing about `ln` and `arctan`, so they are those of the usual complex
interpretation.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

theorem NatCombinationOfPositiveDifferencesNonzeroLaw.complex_away_from_log_cut (E : HeadInterpretation ℂ) : NatCombinationOfPositiveDifferencesNonzeroLaw (complexAwayFromLogCut E) :=
  ⟨(complexWithHeads E).combination⟩

theorem PositiveScaleLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : PositiveScaleLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let S := complexWithHeads E
  ⟨S.scale, S.root, S.neg_mul_pos⟩

theorem QuadraticRadicandNonzeroLaw.complex_away_from_log_cut (E : HeadInterpretation ℂ) : QuadraticRadicandNonzeroLaw (complexAwayFromLogCut E) :=
  ⟨(complexWithHeads E).quadratic⟩

theorem ArccoshDerivativeLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : ArccoshDerivativeLaws (complexAwayFromLogCut E) :=
  let C := complex_with_heads E
  ⟨C.zero, C.root, C.arccosh, C.nhds, C.ne⟩

theorem StrictOrderLaws.strictOrderLaws_real_withHeadInterpretation (E : HeadInterpretation ℝ) : StrictOrderLaws (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨StrictOrderLaws.real.ne, StrictOrderLaws.real.trans⟩

theorem TrigAndExpLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : TrigAndExpLaws (complexAwayFromLogCut E) :=
  let F := TrigAndExpLaws.complexWithHeads E
  ⟨F.sin, F.cos, F.sq, F.cos_two, F.sin_two, F.sin_add, F.cos_add, F.tan_eq, F.cot_eq, F.sec_eq,
    F.csc_eq, F.tan_ne, F.sec_ne, F.cot_ne, F.csc_ne, F.tan_of, F.sec_of, F.cot_of, F.csc_of,
    F.exp, F.exp_ne, F.exp_add, F.sinh, F.cosh, F.hsq, F.sinh_def, F.cosh_def, F.half, F.sinh_exp,
    F.cosh_exp, F.exp_neg, F.tanh_eq, F.coth_eq, F.sech_eq, F.csch_eq, F.tanh_ne, F.sech_ne,
    F.coth_ne, F.csch_ne, F.tanh_of, F.sech_of, F.coth_of, F.csch_of⟩

/-- Only `const_base` has a logarithm; off its cut, its argument is not zero. -/
theorem PowerAlgebraLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : PowerAlgebraLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let A := complex_with_heads E
  ⟨A.add, A.mul_int, A.ne_zero, A.mul_base,
    fun F p h => A.const_base F p (Complex.slitPlane_ne_zero h)⟩

theorem InverseAndHalfIntegerPowerLaws.complex_away_from_log_cut (E : HeadInterpretation ℂ) : InverseAndHalfIntegerPowerLaws (complexAwayFromLogCut E) (powerAwayFromLogCut E) :=
  let P := complex E
  ⟨P.inv, P.any, P.half, P.exp_int⟩

end OSR.Toolkit

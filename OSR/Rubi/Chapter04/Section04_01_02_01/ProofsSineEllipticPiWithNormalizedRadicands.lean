module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules073To081
public import OSR.Toolkit.LinearCombination
import OSR.Rubi.Chapter04.Section04_01_02_01.ProofsRules076To081OfSqrtOfLinearInSinAndSqrtSinInClosedForm
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.ReductionDerivative

@[expose] public section
noncomputable section

/-! # The normalized elliptic chart for the neighboring sine-root rule. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit OSR.FractionalPower

/-- The separately normalized radicands also give a primitive for #76. -/
def rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands : CalculusRule := { rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm with
  id := "integration.rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands"
  legacyId := rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedForm.legacyId }

/-- The inherited elliptic integral of the third kind. -/
noncomputable def rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.heads : List HeadSemantics := rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm.heads

theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.heads rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands .complex :=
  rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm_holds_off_all_cuts

/-- The principal root of `(c+d)/b` exists for a nonreal ratio. -/
theorem rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands_instance :
    let env : String → ℂ := fun k => if k = "b" then 1 - Complex.I else if k = "c" then 4 else if k = "d" then 2 else if k = "e" then ComplexFunctions.arcsin (1 + Complex.I) else if k = "x" then 0 else 1
    AllConditionsHold .complex .complex env rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.conditions ∧ TermIsDefined .complex .complex env rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands.body := by
  norm_num [rubi04_01_02_01Rule076SqrtSinOverSqrtOfLinearInSinClosedFormWithNormalizedRadicands, rubi04_01_02_01Rule077SqrtSinOverSqrtOfLinearInSinClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.complex, PowerExtension.complex, OSR.Toolkit.sin_arcsin,
    Complex.mem_slitPlane_iff, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.inv_re, Complex.inv_im,
    Complex.sub_re, Complex.sub_im, Complex.normSq_apply, ComplexFunctions.sqrt, Complex.cpow_ne_zero_iff,
    intValue?_two_complex, intValue?_neg_one_complex, ← Complex.inv_def]
  constructor
  · intro h; simpa using congrArg Complex.re h
  · intro h
    have hh := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re, Complex.add_im] at hh

end OSR.Rubi

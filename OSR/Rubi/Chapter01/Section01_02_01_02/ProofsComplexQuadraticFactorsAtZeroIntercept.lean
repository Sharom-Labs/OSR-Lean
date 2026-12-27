module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsComplexQuadraticFactors
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules004To026WithPowersOfLinear
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # Complex shared-factor rewrites at arbitrary linear intercept -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private noncomputable def varyingFactorsSample (k : String) : ℂ :=
  if k = "a" || k = "d" then 0 else if k = "m" || k = "p" then 1 / 2 else 1

private noncomputable def constantComplementSample (k : String) : ℂ :=
  if k = "a" || k = "c" || k = "d" then 0 else if k = "m" || k = "p" then 1 / 2 else 1

/-- Combine the exponents locally, retaining the principal-branch phase in the quotient. -/
def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut : CalculusRule := { rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:1"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual false false false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual false false false)]
  offCutComplex := SharedQuadratic.cuts false false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.heads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting false false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex varyingFactorsSample c) ∧
    DefinedWithPowers .complex .complex varyingFactorsSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.body rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut.offCutComplex) := by
  norm_num [varyingFactorsSample, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingComplexFactorsOffCut, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Absorb the constant complementary factor without taking its power separately. -/
def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement : CalculusRule := { rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:1"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting.body (SharedQuadratic.residual true false false)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual true false false)]
  offCutComplex := SharedQuadratic.cuts true false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .eq (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement.heads rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting true false false rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement.conditions,
    ConditionHoldsWithPowers .complex .complex constantComplementSample c) ∧
    DefinedWithPowers .complex .complex constantComplementSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement.body rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement.offCutComplex) := by
  norm_num [constantComplementSample, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewritingConstantComplement, rubi01_02_01_02Version4_16Rule001LinearPowerTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Combine the exponents locally, retaining the principal-branch phase in the quotient. -/
def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut : CalculusRule := { rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:5"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting.body (SharedQuadratic.residual false false true)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual false false true)]
  offCutComplex := SharedQuadratic.cuts false false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .ne (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut.heads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting false false true rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut.conditions,
    ConditionHoldsWithPowers .complex .complex varyingFactorsSample c) ∧
    DefinedWithPowers .complex .complex varyingFactorsSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut.body rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut.offCutComplex) := by
  norm_num [varyingFactorsSample, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingComplexFactorsOffCut, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

/-- Absorb the constant complementary factor without taking its power separately. -/
def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement : CalculusRule := { rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:5"
  result := .app2 .mul (.app2 .div rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting.body (SharedQuadratic.residual true false true)) (.var "I1")
  integrals := [("I1", SharedQuadratic.residual true false true)]
  offCutComplex := SharedQuadratic.cuts true false
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e")))
      (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0), .ne (.var "e") (.int 0), .eq (.var "c") (.int 0)] }

def rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement.heads : List HeadSemantics := []

theorem rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement.heads rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement .complex := .of_off_all_cuts (by decide) <|
  SharedQuadratic.reduction_holds rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting true false true rfl rfl rfl rfl

example : (∀ c ∈ rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement.conditions,
    ConditionHoldsWithPowers .complex .complex constantComplementSample c) ∧
    DefinedWithPowers .complex .complex constantComplementSample
      (undefinedOnBranchCutsOf rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement.body rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement.offCutComplex) := by
  norm_num [constantComplementSample, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewritingConstantComplement, rubi01_02_01_02Version4_16Rule005LinearTimesQuadraticPowerRewriting,
    SharedQuadratic.cuts, SharedQuadratic.primary, SharedQuadratic.linear, SharedQuadratic.quadratic,
    SharedQuadratic.complement, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    PowerExtension.complex, FieldInterpretation.complex, intValue?_eq_some_iff, undefinedOnBranchCutsOf,
    Complex.cpow_natCast, Complex.mem_slitPlane_iff, Complex.add_re, Complex.mul_re, Complex.neg_re,
    Complex.one_re, Complex.one_im, Complex.neg_im, Complex.add_im, Complex.mul_im]

end OSR.Rubi

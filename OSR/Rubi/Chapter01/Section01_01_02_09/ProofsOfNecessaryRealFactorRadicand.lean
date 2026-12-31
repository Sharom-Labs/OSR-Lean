module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules025To081
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Domain of the real linear factorization of an integer quadratic power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A value of the printed residual requires a real square root of `−a*c`.
The square root itself is not a divisor; it need not be nonzero. -/
theorem rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting_radicand_nonnegative_of_residual_defined
    (E : HeadInterpretation ℝ) (env : String → ℝ)
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting.integrals.head!.2) :
    0 ≤ -(env "a" * env "c") := by
  let L := InterpretationLaws.realWithHeads E
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h
  simp only [rubi01_01_02_09Rule025TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.head!] at h
  read_rule at h
  have hr := h.2.1
  change FieldInterpretation.real.rootDefined (-1 * env "a" * env "c") 2 at hr
  rw [RealCounterexample.real_rootDefined_iff] at hr
  linarith

end OSR.Rubi

module

public import OSR.FractionalPower.InverseFunctions
public import OSR.HeadSemantics
import OSR.Toolkit.BranchCutLogarithm

@[expose] public section

/-! # Complex arctangent differentiation with the ordinary logarithm domain -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

/-- The ordinary complex interpretation already restricts arctangent to its
    differentiability domain, independently of the domain of logarithm. -/
theorem ArctanDerivativeLaws.complex_with_heads (E : HeadInterpretation ℂ) :
    ArctanDerivativeLaws (FieldInterpretation.complex.withHeadInterpretation E) where
  ne _ h := Complex.slitPlane_ne_zero h
  arctan _ h := hasDerivAt_arctan_complex h
  nhds u h := (ArctanDerivativeLaws.complex_away_from_log_cut E).nhds u h

end OSR.Toolkit

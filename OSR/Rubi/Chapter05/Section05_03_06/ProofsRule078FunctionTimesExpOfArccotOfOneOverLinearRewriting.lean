module

public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules007To078
import OSR.Rubi.Chapter05.Section05_03_06.ProofsReciprocalPowers -- shake: keep (proof discovery)
import OSR.Toolkit.ReciprocalAffine

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_real_integer_exponents : rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.Holds .real := Toolkit.mul_exp_reciprocal_affine_holds _ .arctan _

theorem rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting_holds_complex_integer_exponents : rubi05_03_06Rule078FunctionTimesExpOfArccotOfOneOverLinearRewriting.Holds .complex := Toolkit.mul_exp_reciprocal_affine_holds _ .arctan _

end

end OSR.Rubi

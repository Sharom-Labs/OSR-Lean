module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_01_05.StatedRules001To064
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.5 #39: rewriting as the same integral. -/
theorem rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule063FunctionTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #40: rewriting as the same integral. -/
theorem rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule064FunctionTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

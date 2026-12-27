module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_05_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.5.1 #29: rewriting as the same integral. -/
theorem rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.conditions
      rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.body rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.result
      rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated_holds_real : rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated_holds_complex : rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule035FunctionTimesPowerOfLinearInArcsechUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.5.1 #30: rewriting as the same integral. -/
theorem rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.conditions
      rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.body rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.result
      rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated_holds_real : rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.HoldsForAllExponents .real :=
  rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated_holds_complex : rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_05_01Rule036FunctionTimesPowerOfLinearInArccschUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

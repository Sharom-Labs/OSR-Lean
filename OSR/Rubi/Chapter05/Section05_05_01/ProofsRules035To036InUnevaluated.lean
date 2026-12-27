module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter05.Section05_05_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.5.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.5.1 #29: rewriting as the same integral. -/
theorem rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.conditions
      rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.body rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.result
      rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated_holds_real : rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated_holds_complex : rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_01Rule035FunctionTimesPowerOfLinearInArcsecUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.5.1 #30: rewriting as the same integral. -/
theorem rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.conditions
      rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.body rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.result
      rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated_holds_real : rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.HoldsForAllExponents .real :=
  rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated_holds_complex : rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_05_01Rule036FunctionTimesPowerOfLinearInArccscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

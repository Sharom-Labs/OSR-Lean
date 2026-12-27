module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.5 #20: rewriting as the same integral. -/
theorem rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule032FunctionTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

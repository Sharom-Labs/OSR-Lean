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
/-- 5.1.5 #33: rewriting as the same integral. -/
theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.conditions
      rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.body rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.result
      rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_real : rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_complex : rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule047TwoLinearPowersTimesPowerOfLinearInArcsinUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.5 #34: rewriting as the same integral. -/
theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.conditions
      rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.body rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.result
      rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_real : rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .real :=
  rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_complex : rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_05Rule048TwoLinearPowersTimesPowerOfLinearInArccosUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

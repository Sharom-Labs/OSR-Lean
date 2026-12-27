module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter06.Section06_01_13.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.13: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.13 #19: rewriting as the same integral. -/
theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.conditions
      rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.body rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.result
      rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule019LinearPowerTimesSinhOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 6.1.13 #20: rewriting as the same integral. -/
theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.conditions
      rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.body rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.result
      rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_two] at *
  tauto

theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_13Rule020LinearPowerTimesCoshOfQuadraticUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule023LinearPowerTimesPowerOfSinhOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_real : rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated_holds_complex : rubi06_01_13Rule024LinearPowerTimesPowerOfCoshOfQuadraticUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

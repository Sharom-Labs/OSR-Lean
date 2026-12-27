module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_02.ProofsRules028To034AndVersion4_16Rules022To026OfSecPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #29: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.body
        rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.result
      rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors, rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionNondegenerate, rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hba0 := fc.sec_ne _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := fc.tan_ne _ hbc.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * I.fn UnaryOperation.sec (e + f * v)) hbb.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_sec fc hba0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hba0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).const_add _)).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  clear hba hbb hbc h1
  simp only [fc.tan_eq, fc.sec_eq] at *
  generalize P.pow (d * (I.cos (e + f * t))⁻¹) m = W1 at *
  have hsc1 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbb_d : d ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw2
  grind


theorem rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real


theorem rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_02Rule029SecPowerTimesSquareOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex


end OSR.Rubi

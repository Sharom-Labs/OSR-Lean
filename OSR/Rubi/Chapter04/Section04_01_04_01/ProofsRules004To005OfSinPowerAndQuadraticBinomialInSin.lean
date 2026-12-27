module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_04_01.StatedRules001To019
public import OSR.Toolkit.IntegerExponents
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_04_01Rule007PowerOfLinearInSinTimesQuadraticBinomialInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule001SinPowerTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule010PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule013PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule006PowerOfLinearInSinTimesQuadraticInSinRewriting
  _root_.OSR.Rubi.rubi04_01_04_01Rule011PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule012PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule002SinPowerTimesQuadraticBinomialInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_04_01Rule003SinPowerTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule015PowerOfLinearInSinTimesQuadraticBinomialInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule014PowerOfLinearInSinTimesQuadraticInSinReduction
  _root_.OSR.Rubi.rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.4.1 #5: rewriting as another integral. -/
theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.conditions
      rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.body
      rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.result rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  revert trig
  casesm* _ ∧ _
  intro trig
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hd0 : b ≠ 0 := by
    rintro rfl
    exact hb10 (by ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (e + f * v))
    hb1p.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (b * I.sin (e + f * t)) m = U
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : m + 2 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .real :=
  rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_off_all_cuts : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.HoldsOffAllCuts .complex :=
  rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_complex : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_off_all_cuts

section
open OSR OSR.Calculus OSR.FractionalPower OSR.SymbolicDerivative Filter Topology

/-- `rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction` with the condition that it needs where a power with an integer exponent has its usual
value at base 0. -/
def rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction with
    id := rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.id ++ "Nondegenerate"
    conditions := rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.conditions ++ [.ne (.var "b") (.int 0)] }

/-- 4.1.4.1 #5 for integer exponents, from the theorem for all exponents. -/
theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (R : IntegerExponentLaws I P) (T : TrigAndExpLaws I)
    (h : ReductionHoldsForAllExponents I P "x" rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.conditions rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.body rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.result rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.integrals) :
    ReductionHolds I "x" (rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.conditions ++ [.ne (.var "b") (.int 0)]) rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.body rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.result
      rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction.integrals := by
  refine h.reductionHolds_of_bases_nonzero R rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    fun env hc t hF => ?_
  have h0 := hF.self_of_nhds
  integer_reading [rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction] at hc h0
  clear hF h
  generalize env "A" = A, env "C" = C, env "b" = b, env "e" = e, env "f" = f, env "m" = m at *
  casesm* _ ∧ _
  have z0 := T.eventually_sin_linear_ne_zero e (f := f) (by assumption) t
  casesm* Exists _, And _ _
  subst_vars
  integer_obligations [z0]

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate_holds_real_integer_exponents : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate.Holds .real :=
  rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.real TrigAndExpLaws.real rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex_integer_exponents : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate.Holds .complex :=
  rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_of_laws_integer_exponents IntegerExponentLaws.complex TrigAndExpLaws.complex rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_off_all_cuts

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate_holds_real : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction) rfl [] (by simp [rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate]) (by simp)
    rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_real.off_all_cuts_real

theorem rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate_holds_complex : rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction) rfl [] (by simp [rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReductionNondegenerate]) (by simp)
    rubi04_01_04_01Rule005SinPowerTimesQuadraticBinomialInSinReduction_holds_off_all_cuts

end

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.x rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.conditions rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.body rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.result
      rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.integrals rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_eq_two_mul_sub_one_of_half_succ_int K (m := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "f") (by decide) (by
      decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have hq2 := ((TrigPair.cos (P := P) A).square u trivial).trans (zpow_ofNat _ 2)
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.of_value ⟨⟨trivial,
      trivial⟩, ⟨⟨trivial, trivial⟩, (definedWithPowers_square trivial)⟩⟩ (.trans (show ((env "A" + env "C") +
      ((((-1 : ℤ) : 𝕜) * env "C") * P.pow ((1 * I.cos u)) ((2 : ℤ) : 𝕜))) = (env "A" + (env "C" *
      P.pow (I.sin u) ((2 : ℤ) : 𝕜))) from (by
          push_cast
          rw [K.pow_two, K.pow_two]
          linear_combination env "C" * hq2))
      (congrArg (fun w => (env "A" + (env "C" * P.pow (I.sin w) ((2 : ℤ) : 𝕜)))) hφ).symm)))) (.pow K
      (.sub_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (.mul (.lit (-1)) (.lit 1))) (jm - 1) (by ring)))) (by ring) (by ring) (by ring) (by
      ring)

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution .real :=
  rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_04_01Rule004SinPowerTimesQuadraticBinomialInSinSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi4121r63` with the condition `f ≠ 0`. -/
def rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate : CalculusRule :=
  { rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction with
    id := rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "d") (.int 2)))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .gt (.var "n") (.int 0),
    .gt (.int 1) (.var "n"),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.2.1 #63: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.conditions
      rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.body
        rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.result
      rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate, rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3, hl1, ho1, ho2, hi1, hi2, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.sin (e + f * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * I.sin (e + f * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (e + f * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => c + d * I.sin (e + f * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * I.sin (e + f * t)) (n + (-1)) = P.pow (c + d * I.sin (e + f * t)) n /
    (c + d * I.sin (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.sin (e + f * t)) (m + 1) = P.pow (a + b * I.sin (e + f * t)) m *
    (a + b * I.sin (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * I.sin (e + f * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.sin (e + f * t)) (m + 1) = W2 at *
  generalize P.pow (c + d * I.sin (e + f * t)) n = W3 at *
  generalize P.pow (a + b * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  generalize hz1 : a + b * sn1 = z1 at *
  generalize hz2 : c + d * sn1 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : a ^ 2 + -b ^ 2 = w2 at *
  generalize hw3 : c ^ 2 + -d ^ 2 = w3 at *
  generalize hw4 : m + 1 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1 hz2
  grind

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_real : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .real :=
  rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_complex : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.conditions rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.body rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.result rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (d * I.sin
      (e + f * x)) 2 * (d * I.sin (e + f * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hr2 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H7
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H8 ⊢
  refine ⟨⟨⟨hr1, hr2, (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))⟩, hr1, Or.inr hp2.1, H8⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule065SinToThreeHalvesOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.conditions rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.body rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.result rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "a" = a, env "b" = b at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨H8, H9, H10⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := c + d * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (c + d * I.sin (e + f * x)) 2 * (c + d * I.sin (e + f * x))) 1 H8
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hr2 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a + b * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H10 ⊢
  have hn2 : I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
      (c + d * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show I.root (a + b * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) * I.root
        (c + d * I.sin (e + f * x)) 2 = I.root (a + b * I.sin (e + f * x)) 2 * I.root
        (c + d * I.sin (e + f * x)) 2 * (a + b * I.sin (e + f * x)) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))) ((L.root_ne_zero hr1
        (L.pow.ne_zero _ _ H8)))) ((L.pow.ne_zero _ _ H9))
  refine ⟨⟨⟨hr2, hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨Or.inr hp2.1, hr1⟩, hn2⟩,
      ⟨pow_ne_zero _ (H7), pow_ne_zero _ (H7)⟩, ?_⟩
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr2 (L.pow.ne_zero _ _ H9))
  have hx2 : I.root (c + d * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx3 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ hr2
  generalize I.sin (e + f * x) = X1 at *
  generalize I.root (c + d * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  obtain rfl : c = -(d * X1) + X2 ^ 2 := by linear_combination -hs1
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : (-(b * X1) + X3 ^ 2) + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_real : rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .real := rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_complex : rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_02_01Rule066ThreeHalvesPowerOfLinearInSinOverThreeHalvesPowerOfLinearInSinExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction_holds_complex : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction_holds_real : rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate) rfl []
    (by simp [rubi04_01_02_01Rule064TwoPowersOfLinearInSinReduction, rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate]) (by simp)
    rubi04_01_02_01Rule064TwoPowersOfLinearInSinReductionNondegenerate_holds_real.off_all_cuts_real

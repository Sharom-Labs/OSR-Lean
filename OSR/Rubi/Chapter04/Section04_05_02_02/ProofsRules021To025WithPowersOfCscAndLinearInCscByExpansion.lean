module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body (rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_02Rule023CscOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [*]; grobner)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.2.2 #25: splitting into two integrals. -/
theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions
      rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result
      rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  intro env hcs t hF
  simp [rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨⟨hbd, hbe⟩, hbf⟩, hbg⟩ := hF
  obtain ⟨hn1, he1⟩ := hcs
  have hba0 := fc.csc_ne _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbd0 := fc.csc_ne _ hbd.self_of_nhds
  have hbe2 := ic.root_sq _ hbe.self_of_nhds
  have hbf0 := fc.csc_ne _ hbf.self_of_nhds
  obtain ⟨hbga0, hbgb0⟩ :=
    hbg.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (a + b * I.fn UnaryOperation.csc (e + f * x)) 2 = 0 ∨ P.powDefined
    (I.root (a + b * I.fn UnaryOperation.csc (e + f * x)) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * I.fn UnaryOperation.csc (e + f * x) = 0 ∨ P.powDefined
    (c + d * I.fn UnaryOperation.csc (e + f * x)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbg] with x hba hbb hbc hbd hbe hbf hbg
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbg0 := hbg.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbf hbg h1 h2
  simp only [fc.csc_eq] at *
  generalize I.root (a + b * (I.sin (e + f * t))⁻¹) 2 = z1 at *
  generalize I.root (g * (I.sin (e + f * t))⁻¹) 2 = z2 at *
  have hsc2 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hz9 : c + d * sn1⁻¹ = z9 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz9
  grind

theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real HalfIntegerPowerLaws.real InverseFunctionDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_02Rule025CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex HalfIntegerPowerLaws.complex
    InverseFunctionDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c,
      env "d" = d at *
  obtain ⟨H1, hq1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨⟨H8, H9⟩, H10, H11⟩, H12, H13⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  refine ⟨⟨⟨⟨H12, hr1⟩, H12, H11⟩, ⟨⟨H12, hr1⟩, H12, H11⟩, H12, H13⟩, ⟨H7, H7⟩, ?_⟩
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule021CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.conditions rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.body rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.result rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "g" = g, env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11, H12⟩, H13, H14⟩ := hF
  replace H10 := H10.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H10 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x))) 1 H10
      (by push_cast; ring) (by simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H14 (by linear_combination h)
  have hn8 : I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) ≠ 0 := by
    rw [show I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + d * I.fn .csc (e + f * x)) = I.root (a + b * I.fn .csc (e + f * x)) 2 * (c + I.fn .csc (e + f * x) * d) by ring]
    exact mul_ne_zero ((L.root_ne_zero H12 hn5)) (hn7)
  refine ⟨⟨⟨⟨H13, Or.inr hp1.1⟩, ⟨H13, H12⟩, (L.root_ne_zero H12 hn5)⟩, ⟨H13, Or.inr hp1.1⟩, ⟨⟨H13, H12⟩, H13⟩, hn8⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H9)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H12 hn5)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H12
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero, pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_real : rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule022CscToThreeHalvesTimesSqrtOfLinearInCscOverLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

end OSR.Rubi

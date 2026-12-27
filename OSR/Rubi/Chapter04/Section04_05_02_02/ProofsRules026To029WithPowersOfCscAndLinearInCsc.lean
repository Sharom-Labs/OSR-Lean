module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ConstantAngle
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.ThreeHalves
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus
set_option maxHeartbeats 170000

theorem rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real_integer_exponents : rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body (rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[0]!).2 (rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[0]! ∈ rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  have g1 := guards _ (show rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions[1]! ∈ rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions by simp [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion])
  clear guards
  norm_num [rubi04_05_02_02Rule027CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.csc] at g0 g1 hw ⊢
  generalize Real.sin (env "e" + env "f" * w) = sn at *
  simp only [← inv_pow] at *
  generalize sn⁻¹ = s at *
  generalize env "a" = a at *
  generalize env "b" = b at *
  generalize env "c" = c at *
  generalize env "d" = d at *
  try casesm* _ ∧ _
  have hs : Real.sqrt (a + b * s) ^ 2 = a + b * s := Real.sq_sqrt (by assumption)
  generalize Real.sqrt (a + b * s) = u at *
  generalize hK : b*c + -(a*d) = k at *
  generalize hD : c+d*s = v at *
  have kn : k ≠ 0 := by assumption
  have vn : v ≠ 0 := by assumption
  have un : u ≠ 0 := by assumption
  repeat' apply And.intro
  all_goals first | assumption | (field_simp [kn,vn,un]; grobner)

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨⟨H8, H9⟩, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  replace H9 := H9.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 5 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 3 H9 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := g * I.fn .csc (e + f * x)) (e := 5 * 2⁻¹) (r := I.root
      (g * I.fn .csc (e + f * x)) 2 * (g * I.fn .csc (e + f * x)) ^ 2) 2 H9
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, and_true]
  have hn1 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by
      linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn2 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn3 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := fun h => H13 (by
      linear_combination (c + I.fn .csc (e + f * x) * d) * h)
  refine ⟨⟨⟨⟨⟨H12, hr1⟩, H12, H11⟩, H12, hn2⟩, ⟨⟨H12, hr1⟩, H12⟩, ⟨H12, H11⟩, hn3⟩, ⟨mul_ne_zero
      (H7) (H1), mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hn5 : I.fn .csc (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H9)
      (by linear_combination g * h)
  have hs1 := L.root_sq _ hr1
  have hs2 := L.root_sq _ H11
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (g * X1) 2 = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  have hd_hs1 : X1 ≠ 0 := by
      simp only [ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, one_ne_zero,
        pow_eq_zero_iff, not_false_eq_true, or_self, *]
  obtain rfl : g = X2 ^ 2 / X1 := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  obtain rfl : a = -(b * X1) + X3 ^ 2 := by linear_combination -hs2
  generalize eD1 : b * c + -1 * (-(b * X1) + X3 ^ 2) * d = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real

theorem rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule029CscToFiveHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.conditions rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.body rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.result rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "e" = e, env "f" = f, env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H2, H4, H8⟩ := hc
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hn1 : a - b ≠ 0 := fun h => H2 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H2 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.add_mul_csc_ne_zero_of_sqrt_defined L.fn a b e f x H4 hn3 (L.fn.csc_ne _ H9)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.2.1.1.2) (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  refine ⟨⟨⟨H12, ⟨H12, H11⟩, (L.root_ne_zero H11 hn5)⟩, H12, ⟨⟨H12, H11⟩, H12⟩, H13⟩, ⟨H8, H8⟩, ?_⟩
  have hx1 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H11 hn5)
  have hn7 : c + I.fn .csc (e + f * x) * d ≠ 0 := fun h => H13 (by linear_combination I.root (a + b * I.fn .csc (e + f * x)) 2 * h)
  have hn8 : c + d * I.fn .csc (e + f * x) ≠ 0 := fun h => hn7 (by linear_combination h)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize I.root (a + b * X1) 2 = X2 at *
  generalize eD1 : c + d * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_real : rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .real := rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.real .real

theorem rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_complex : rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_05_02_02Rule028CscSquaredOverProductOfSqrtOfLinearInCscAndLinearInCscExpansion_holds_of_laws InterpretationLaws.complex .complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem csc_power_three_halves {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {u : 𝕜} (h : P.powDefined u (3 * 2⁻¹)) :
    I.rootDefined u 2 ∧ u ≠ 0 ∧ I.root u 2 ≠ 0 ∧ P.pow u (3 * 2⁻¹) = u * I.root u 2 := by
  have u0 := L.pow.ne_zero _ _ h
  have hr : I.rootDefined u 2 := L.root_of_half u _ 2 h (by norm_num)
  refine ⟨hr, u0, fun e => u0 (by rw [← L.root_sq u hr, e]; ring), ?_⟩
  rw [show (3 : 𝕜) * 2⁻¹ = 2⁻¹ + ((1 : ℤ) : 𝕜) by push_cast; norm_num, L.pow.pow_add_int _ _ _ u0, L.pow_half u u0, zpow_one, mul_comm]

/-- RUBI 4.5.2.2 #26, off the branch cut of the new base -/
def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts : CalculusRule := { rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting with
  id := "integration.rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
  description := "RUBI 4.5.2.2 #26, off the branch cut of the new base" }

/-- The heads `rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env _ x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts] at hF ⊢
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "c" = c, env "g" = g at *
  obtain ⟨⟨hd, hu⟩, ⟨⟨-, hA⟩, -⟩, h0⟩ := hF
  obtain ⟨hu, u0, R0, eu⟩ := csc_power_three_halves L (hu.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn)
  have hz' : I.rootDefined (b + a * I.sin (e + f * x)) 2 := L.root_of_half _ _ 1 hz (by norm_num)
  have w0 := L.pow.ne_zero _ _ hz
  have W0 := L.root_ne_zero hz' w0
  obtain ⟨A0, k0⟩ := mul_ne_zero_iff.1 h0
  have d0 := left_ne_zero_of_mul u0
  have s0 := L.fn.csc_ne _ hd
  have g1 := FunctionHasDerivativeAt.csc L.fn hd rfl
  have v0 : I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact inv_ne_zero s0
  have rA := L.ne_zero_of_root_ne_zero hA A0
  have n0 : d + c * I.sin (e + f * x) ≠ 0 := by
    intro h
    rw [L.fn.csc_eq] at k0
    exact k0 (by field_simp; linear_combination h)
  refine ⟨⟨hz', mul_ne_zero W0 n0⟩, ⟨⟨⟨d0, ⟨d0, hd, v0, g1⟩, hu⟩, w0, hz'⟩, ⟨hd, rA, g1⟩, hA⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at *
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    obtain ⟨W, hW⟩ : ∃ W, W = b + a * s := ⟨_, rfl⟩
    rw [← hW] at w0 ⊢
    field_simp
    rw [hW]
    ring
  · rw [eu, L.fn.csc_eq]
    generalize I.root (g * (I.sin (e + f * x))⁻¹) 2 = R at *
    generalize I.root (a + b * (I.sin (e + f * x))⁻¹) 2 = Q at *
    generalize I.root (b + a * I.sin (e + f * x)) 2 = W at *
    generalize I.sin (e + f * x) = s at *
    rw [show c + d * s⁻¹ = (d + c * s) * s⁻¹ by field_simp; ring]
    field_simp

theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hc
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `e = π/2 − 1`, `a = d = 2`, `b = c = f = g = 1`, at `x = 1`.
The new radicand is `3`, and both denominators are nonzero. -/
theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAwayFromBranchCuts]))

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_cosecant_root_split {A B s : ℝ} (hA : 0 ≤ A) (h : B = A * s) :
    √|B| = √A * √|s| := by
  rw [h, abs_mul, abs_of_nonneg hA, Real.sqrt_mul hA]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.app2 .mul (.var "g") (.app2 .root (.app1 .abs (.var "g")) (.int 2))) (.var "I1")
    integrals := [("I1", (.pow (.app2 .mul (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2))
      (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int (-1))))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, and `x = 1`.
The source radicand is `3`, and the linear denominators are nonzero. -/
theorem rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule026CscToThreeHalvesOverProductOfSqrtOfLinearInCscAndLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "c" = c, env "g" = g at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.2.1.1.2 hB
  have hpow := hF.1.2.resolve_left fun ⟨n, hn, _⟩ => three_half_ne_int n hn
  change (0 < g * s⁻¹ ∨ g * s⁻¹ ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = k) at hpow
  have hg := hpow.resolve_right fun ⟨_, k, hk⟩ => three_half_ne_int k hk
  have hH : g = (g * s⁻¹) * s := by field_simp
  have hG := real_cosecant_root_split hg.le hH
  have hQ : d + c * s = (c + d * s⁻¹) * s := by field_simp; ring
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hbn : √|b + a * s| ≠ 0 := by rw [hC]; exact mul_ne_zero hF.2.2.1 hs'
  have hqn : d + c * s ≠ 0 := by rw [hQ]; exact mul_ne_zero hF.2.2.2 hs
  refine ⟨⟨abs_nonneg _, fun _ => ⟨hbn, hqn⟩⟩, abs_nonneg _, ?_⟩
  change _ = (g * s⁻¹) ^ (3 * 2⁻¹ : ℝ) * _
  rw [show (3 * 2⁻¹ : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hg,
    Real.rpow_one, ← Real.sqrt_eq_rpow, hG, hC, hQ]
  field_simp [hF.2.2.1, hF.2.2.2]

end OSR.Rubi

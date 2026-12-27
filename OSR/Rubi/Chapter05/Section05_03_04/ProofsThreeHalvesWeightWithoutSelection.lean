module

public import OSR.FractionalPower.HalfPowers
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse tangent with a quadratic weight to the power −3/2 -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:29"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0)] }

def rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws (L : InterpretationLaws I P) (ac : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.conditions rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.body rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.result rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.integrals := by
  refine L.reduction_holds (derivative% rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions, rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨rfl, H2⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have H3 : d ≠ 0 := by
    intro h
    apply L.pow.ne_zero _ _ H7
    simp [h]
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d + c ^ 2 * d
      * x ^ 2) 2 * (d + c ^ 2 * d * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 1 + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * ((a + b * I.arctan (c * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1) (r := P.pow (a + b
      * I.arctan (c * x)) p * (a + b * I.arctan (c * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.arctan (c * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.arctan (c * x)) p * ((a + b * I.arctan (c * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : c * d * I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := by
    rw [show c * d * I.root (d + c ^ 2 * d * x ^ 2) 2 = c * d * I.root (d + c ^ 2 * d
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + c ^ 2 * d * x ^ 2) 2 = d * I.root (d + c ^ 2 * d * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arctan ac H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.arctan ac H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.arctan (c * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : 1 + (c * x) ^ 2 ≠ 0 := (ac.ne _ H5)
  have hx4 : d + c ^ 2 * d * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + (c * x) ^ 2 = D2 at *
  generalize eD3 : d + c ^ 2 * d * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.realWithHeads E) (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _))
    fun E _ => rubi05_03_04Rule035PowerOfLinearInArctanOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction with
  id := "integration.rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:30"
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))] }

def rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (hp : HalfIntegerPowerLaws I P) (ic : InverseFunctionDerivativeLaws I) (atc : ArctanDerivativeLaws I):
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.body rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.result
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions, rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_halves I, false_or] at *
  simp only [hp.pow_three, hp.def_three, Filter.eventually_and] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  have he1 := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, (¬c = 0 ∧ ¬d = 0) ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨
    P.powDefined (c * d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬I.root (d + (c ^ 2 * d) * x ^ 2) 2 = 0 ∨ P.powDefined
    (d * I.root (d + c ^ 2 * d * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbf, hbbi] with x hba hbb hbc hbd hbe hbf hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe
    have hbf0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbf
    have hbf1 : I.root (d + c ^ 2 * d * x ^ 2) 2 ≠ 0 := fun h => hbf0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd2.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).const_mul
    _).fun_mul (((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind))).fun_neg).fun_add (((hasDerivAt_id' t).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbe0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_inv
    (by grind)))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbf hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.arctan ((c * t)⁻¹) = z2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz5 : a + b * z2 = z5 at *
  have hbf_z1 : z1 ≠ 0 := by
    rintro rfl
    simp at hbf0
  field_simp
  subst hz5
  grind

theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (HalfIntegerPowerLaws.real_with_heads E) (InverseFunctionDerivativeLaws.real_with_heads E)
      (ArctanDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
      rubi05_03_04Rule036PowerOfLinearInArccotOverQuadraticBinomialToThreeHalvesReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (HalfIntegerPowerLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E)
        (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi

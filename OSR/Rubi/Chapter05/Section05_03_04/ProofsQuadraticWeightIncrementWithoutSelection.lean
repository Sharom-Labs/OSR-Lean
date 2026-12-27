module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules033To035WithPowersOfQuadraticBinomialByReduction
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules036To037WithPowersOfQuadraticBinomialByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Inverse-tangent recurrences increasing the quadratic exponent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate with
  id := "integration.rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:27"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.body rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.result
      rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions, rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hc, hq⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:34"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hq⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc : c ≠ 0 := hbba0
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule034QuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate with
  id := "integration.rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:31"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.conditions
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.body rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.result
      rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions, rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hc, hq⟩ := hcs
  subst he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan (c * t)) (p + (-1)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.arctan (c * t)) (p + (-2)) = P.pow (a + b * I.arctan (c * t)) p /
    (a + b * I.arctan (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W3 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanReductionListCopyWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:32"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

def rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hq⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-2)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.arctan ((c * x)⁻¹)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro hz
    apply hba0
    simp [hz]
  have hq2 : (q + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hc : c ≠ 0 := hbba0
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + c ^ 2 * d * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.arctan ((c * v)⁻¹)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbc.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = P.pow (a + b * I.arctan ((c * t)⁻¹))
    p / (a + b * I.arctan ((c * t)⁻¹)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp3 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W3 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W5 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz6
  grind

theorem rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi

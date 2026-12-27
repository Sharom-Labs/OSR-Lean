module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules075To076OfXPowerAndQuadraticBinomialPowerByReduction
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter05.Section05_03_04.ProofsRules113To114AndUnreleasedRules154To155OfXPowerAndQuadraticBinomialPowerByParts
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.RetainedComplexCuts

@[expose] public section
noncomputable section

/-! # Monomial and quadratic weights with balanced exponents -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

def rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate with
  id := "integration.rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p:67"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0)] }

def rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.body rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.result
      rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions, rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, hc, hm⟩ := hcs
  subst he1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd : d ≠ 0 := by
    intro h
    exact hbb0 (by simp [h])
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (atc.arctan _ hbc.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbci hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arctan _)) fun E _ =>
    rubi05_03_04Rule075XPowerTimesQuadraticBinomialPowerTimesLinearInArctanReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

def rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions : CalculusRule := { rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction with
  id := "integration.rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:5 Inverse trig functions/5.3 Inverse tangent/5.3.4 u (a+b arctan(c x))^p.m:76"
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "q"))) (.int 2)) (.int 0),
    .ne (.var "m") (.int 0)] }

def rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads : List HeadSemantics := []

theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.conditions
      rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.body rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.result
      rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions, rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, he2, hm⟩ := hcs
  subst he1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hc : c ≠ 0 := hbca0
  have hd : d ≠ 0 := by
    intro h
    exact hbb0 (by simp [h])
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hba.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => d + c ^ 2 * d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (atc.arctan _ hbd.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_neg)).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbdi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp; ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  field_simp
  grind

theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads], fun E _ =>
    rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.realWithHeads E).pow (ArctanDerivativeLaws.real_with_heads E)⟩

theorem rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions.heads])
    (fun _ _ => branchCutsAreThin_of_subset (by decide) (by simp)
      (Section05_03_04.branchCutsAreThin_arccot (by decide))) fun E _ =>
    rubi05_03_04Rule076XPowerTimesQuadraticBinomialPowerTimesLinearInArccotReductionWithDenominatorConditions_holds_of_laws _ _ (InterpretationLaws.complex_away_from_log_cut E).pow (ArctanDerivativeLaws.complex_away_from_log_cut E)

end OSR.Rubi

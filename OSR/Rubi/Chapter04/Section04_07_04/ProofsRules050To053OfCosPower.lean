module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_07_04.StatedRules034To053OfThreePowersOfSinOrCos
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_07_04.Lemmas.DoubleAnglePowers
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantOffCut
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 4.7.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.7.4 #48: raising `m` by 2. -/
theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.conditions
      rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.body rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.result
      rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ⟨hn1, he2⟩, -, hl1, hn2, hn3, hi1, hi2, hi3⟩ := hcs
  have hn1 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hn1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * I.sin (a + b * x)) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.cos (a + b * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  have hg3 : ¬e ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => e * I.sin (a + b * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => f * I.cos (a + b * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => a + b * v) (fc.cos _)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => g * I.sin (c + d * v)) hbc.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => c + d * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e * I.sin (a + b * t)) (m + 1) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * I.cos (a + b * t)) (n + 1) = P.pow (f * I.cos (a + b * t)) n *
    (f * I.cos (a + b * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e * I.sin (a + b * t)) (m + 2) = P.pow (e * I.sin (a + b * t)) m *
    (e * I.sin (a + b * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  have hb2 : d * b⁻¹ = 2 := by assumption
  have hb3 : b ≠ 0 := by
    rintro rfl
    simp at hb2
  have hb4 : d = 2 * b := by
    field_simp at hb2
    linear_combination hb2
  have hb5 : c = 2 * a := mul_left_cancel₀ hb3 (by
    have h0 : b * c + -(a * d) = 0 := by assumption
    rw [hb4] at h0
    linear_combination h0)
  have hb6 : c + d * t = 2 * (a + b * t) := by
    rw [hb4, hb5]
    ring
  have hb7 := fc.sin_two (a + b * t)
  have hb8 := fc.cos_two (a + b * t)
  rw [← hb6] at hb7 hb8
  generalize P.pow (e * I.sin (a + b * t)) (m + 1) = W1 at *
  generalize P.pow (f * I.cos (a + b * t)) (n + 1) = W2 at *
  generalize P.pow (e * I.sin (a + b * t)) (m + 2) = W3 at *
  generalize P.pow (e * I.sin (a + b * t)) m = W4 at *
  generalize P.pow (f * I.cos (a + b * t)) n = W5 at *
  generalize P.pow (g * I.sin (c + d * t)) p = W6 at *
  have hsc6 := fc.sq (a + b * t)
  generalize I.sin (a + b * t) = sn1 at *
  generalize I.cos (a + b * t) = cs1 at *
  have hsc8 := fc.sq (c + d * t)
  generalize I.sin (c + d * t) = sn2 at *
  generalize I.cos (c + d * t) = cs2 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbb_f : f ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbb_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbb0
  have hbc_g : g ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn2 : sn2 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 2 * p + 2 = w1 at *
  generalize hw2 : m + p + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_real : rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .real :=
  rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_complex : rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_07_04Rule050TwoSinPowersTimesCosPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- RUBI 4.7.4 #49, with absolute values -/
def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm : CalculusRule :=
  { rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm"
    result := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))) (.var "p")) (.pow (.app2 .mul (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p")) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.int (-1)))) (.var "I1"))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.pow (.app1 .abs (.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))) (.pow (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "n"))) (.pow (.app1 .abs (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.var "p"))))]
    description := "RUBI 4.7.4 #49, with absolute values" }

/-- The heads `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads : List HeadSemantics := []

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t h0 => ?_
  simp only [AllIntegrandsDefined, and_true]
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingRealForm] at hc h0 ⊢
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hc h0 ⊢
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and, and_true, realWithHeads_pow_eq, realWithHeads_pow_defined_iff] at hc h0 ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have h1 : b * c + -1 * a * d = 0 := hc.1
  have b0 : b ≠ 0 := hc.2.1.1
  have h2 : d * b⁻¹ = 2 := hc.2.1.2
  have hd : d = 2 * b := by field_simp at h2; linear_combination h2
  have hs : ∀ x, (FieldInterpretation.real.withHeadInterpretation E).sin (c + d * x) = 2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) := fun x => by
    rw [← L.fn.sin_two]
    congr 1
    refine mul_left_cancel₀ b0 ?_
    linear_combination h1 + (a + b * x) * hd
  have cS : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x)) t := (Real.continuous_sin.comp (by fun_prop)).continuousAt
  have cC : ContinuousAt (fun x => (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) t := (Real.continuous_cos.comp (by fun_prop)).continuousAt
  simp only [hs, abs_pos, ne_eq, abs_eq_zero, true_and, and_true] at h0 ⊢
  obtain ⟨K, hK⟩ := exists_eventually_rpow_eq_mul_abs_rpow (u := fun x => g * (2 * (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x))) (w := fun x => (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) * (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x)) (κ := 2 * g) (p := p) (t := t)
    (cS.mul cC) (.of_forall fun x => by beta_reduce; ring) (by tauto)
  refine ⟨K * (|e| ^ p)⁻¹ * (|f| ^ p)⁻¹, hK.mono fun x ⟨w0, hscale⟩ hF => ?_⟩
  beta_reduce at w0 hscale
  have s0 := left_ne_zero_of_mul w0
  have c0 := right_ne_zero_of_mul w0
  have e0 : e ≠ 0 := by
    rintro rfl
    simp at hF
  have f0 : f ≠ 0 := by
    rintro rfl
    simp at hF
  generalize (FieldInterpretation.real.withHeadInterpretation E).sin (a + b * x) = S at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).cos (a + b * x) = C at *
  have s1 := abs_rpow_ne s0 p; have c1 := abs_rpow_ne c0 p; have e1 := abs_rpow_ne e0 p; have f1 := abs_rpow_ne f0 p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [mul_eq_zero, two_ne_zero, e0, f0, s0, c0, or_false, false_or,
      not_false_eq_true, true_and, true_or, and_true] using hF.1
  · have he := abs_rpow_ne (mul_ne_zero e0 c0) p
    have hf := abs_rpow_ne (mul_ne_zero f0 s0) p
    simpa only [mul_eq_zero, two_ne_zero, s0, c0, e0, f0, he, hf, or_false, false_or,
      not_false_eq_true, true_and, true_or, and_true] using hF.2
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring
  · rw [hscale]
    simp only [abs_mul_rpow]
    field_simp <;> ring

/-- RUBI 4.7.4 #49, off the branch cuts of the new bases -/
def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting with
    id := "integration.rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))]
    description := "Double-angle rewriting off the cuts of the extracted powers" }

/-- The heads `rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "e") (.app1 .cos (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p")), ((.app2 .mul (.var "f") (.app1 .sin (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.var "p"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions F' rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.result rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have hG := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hF.2)
  have hC := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.1)
  have hS := mul_ne_zero_iff.mp (L.pow.ne_zero _ _ hz.2)
  have hl := double_angle_logarithmic_derivative hc.1 hc.2.1.1 hc.2.1.2 hS.2 hC.2
  refine ⟨⟨complex_power_defined_add hF.1.1 hz.1, complex_power_defined_add hF.1.2 hz.2⟩, ⟨⟨hG, hF.2⟩, ⟨hC, hz.1⟩, hS, hz.2⟩, ?_, ?_⟩
  · rw [hl]; ring
  · let U := e * (FieldInterpretation.complex.withHeadInterpretation E).cos (a + b * x)
    let V := f * (FieldInterpretation.complex.withHeadInterpretation E).sin (a + b * x)
    let W := g * (FieldInterpretation.complex.withHeadInterpretation E).sin (c + d * x)
    have hU : U ≠ 0 := mul_ne_zero hC.1 hC.2
    have hV : V ≠ 0 := mul_ne_zero hS.1 hS.2
    change W ^ p * (U ^ p * V ^ p)⁻¹ * (U ^ (m + p) * V ^ (n + p)) = U ^ m * V ^ n * W ^ p
    simp only [Complex.cpow_add _ _ hU, Complex.cpow_add _ _ hV]
    field_simp [Complex.cpow_ne_zero_iff, hU, hV]

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.conditions rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.body rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hcs := L.allConditionsHold_of_conditions_with_heads hcs
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts] at hcs
  slope_values [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewriting] at hcs
  simp only [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have b0 : env "b" ≠ 0 := by tauto
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_cosine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "e") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers], ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "a") (b := env "b") b0).const_mul (c := env "f") (by tauto)).congr fun v => by
      slope_values [evalWithPowers]⟩

theorem rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts.heads]) rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts_holds_of_laws E (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_07_04Rule052CosPowerTimesTwoSinPowersRewritingAwayFromBranchCuts]))

end OSR.Rubi

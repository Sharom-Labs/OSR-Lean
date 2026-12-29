module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.HalfPowerLaws
public import OSR.Toolkit.IntegralFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
public import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.HalfAngleIntegralFunctions
import OSR.Toolkit.HalfAnglePairExamples
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: off the argument cut of `CosIntegral` and `SinIntegral`

`θ` is `arccos (±1 + d x²)` or `arcsin (c + d x²)` with `c² = 1`.  The integrals are those of
`OSR.Toolkit.HalfAngleIntegralFunctions`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {Ci Si : 𝕜 → 𝕜} {DC DS : Set 𝕜}

def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:15"
  offCutComplex := [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0)] }

def rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hz : ∀ u, I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  have hb0 := hcs
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hz _ h1 (sub_eq_zero.mpr (Eq.symm (by norm_num)))
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(d⁻¹ * b⁻¹)) e1 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.1 h6]; field_simp
  linear_combination (b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
      (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

theorem rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := 1
    have hb : b ≠ 0 := hcs

    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm (by norm_num [c])))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arccos (c + d * v ^ 2)) * (2 * b)⁻¹
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arccos_one_add h0 hd hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const ((2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne]
  · exact rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule015OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (fun _ h => Complex.slitPlane_ne_zero h)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:16"
  offCutComplex := [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0)] }

def rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    {cs : List Condition}
    (hparams : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      env "b" ≠ 0 ∧ (I.fnDefined .arccos (-1) → env "d" ≠ 0))
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" cs
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have ⟨hb0, hd0⟩ := hparams env hcs
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hd0 h1 h
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := -(d⁻¹ * b⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(d⁻¹ * b⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination -(b⁻¹ * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a
      * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7

theorem rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := -1
    have hb : b ≠ 0 := hcs

    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm (by norm_num [c])))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arccos (c + d * v ^ 2)) * (2 * b)⁻¹
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arccos_neg_one_add h0 hd hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const ((2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne]
  · exact rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (cs := rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions)
      (fun env hc => by
        refine ⟨?_, fun h => (Complex.slitPlane_ne_zero h (by norm_num)).elim⟩
        simpa [rubi05_01_06Rule016OneOverLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers] using hc)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:24"
  offCutComplex := [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0)] }

def rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hz : ∀ u, I.fnDefined .arccos u → 1 - u ^ 2 ≠ 0)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  have hb0 := hcs
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hz _ h1 (sub_eq_zero.mpr (Eq.symm (by norm_num)))
  have H := C.halfAnglePairLaws_arccos_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := -(d * v ^ 2)) (r₂ := 2 + d * v ^ 2)
      (r₃ := -(2 * d * v ^ 2) + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := 2⁻¹ * d⁻¹ * (b ^ 2)⁻¹) e2 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (-(d * v ^ 2)) 2)⁻¹ * (I.root 2 2)⁻¹) = -d⁻¹ * (I.sin (θ v * 2⁻¹) * v⁻¹) :=
      by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)) - I.sin (a *
        (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

theorem rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := 1
    have hb : b ≠ 0 := hcs

    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm (by norm_num [c])))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arccos (c + d * v ^ 2)) * (2 * b)⁻¹
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arccos_one_add h0 hd hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const ((2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne]
  · exact rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule024OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (fun _ h => Complex.slitPlane_ne_zero h)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .add (.int (-1)) (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:25"
  offCutComplex := [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.ne (.var "b") (.int 0)] }

def rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    {cs : List Condition}
    (hparams : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      env "b" ≠ 0 ∧ (I.fnDefined .arccos (-1) → env "d" ≠ 0))
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" cs
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have ⟨hb0, hd0⟩ := hparams env hcs
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d at *
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hd0 h1 h
  have H := C.halfAnglePairLaws_arccos_neg_one_add hv.self_of_nhds hd ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.roots_eq_half_arccos (r₁ := 2 - d * v ^ 2) (r₂ := d * v ^ 2)
      (r₃ := 2 * d * v ^ 2 + -(d ^ 2 * v ^ 4)) h (by ring) (by ring) (by ring)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arccos (-1 + d * v ^ 2)) * (b⁻¹ * 2⁻¹) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arccos (-1 + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  have c5 := C.root_pos _ C.two_pos
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, c5]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := 1) si ci hDS hb0 (one_pow 2) (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds (by simpa using hD.self_of_nhds)
  simp only [one_mul (b⁻¹ * 2⁻¹)] at e1 e2
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) (h := d⁻¹ * b⁻¹) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := -(2⁻¹ * d⁻¹ * (b ^ 2)⁻¹)) e1 (by
      rfl))
    (by field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * ((I.root (d * v ^ 2) 2)⁻¹ * (I.root 2 2)⁻¹) = d⁻¹ * (I.cos (θ v * 2⁻¹) * v⁻¹) := by
    rw [HalfAnglePairLaws.div_root_mul_root_two_eq C h5.2.2.1 h6]; field_simp
  linear_combination ((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2.2.2 +
    -(((b ^ 2)⁻¹ * 2⁻¹) * (I.cos (a * (b⁻¹ * 2⁻¹)) * Ci ((a + b * θ v) * (b⁻¹ * 2⁻¹)) + I.sin (a *
        (b⁻¹ * 2⁻¹)) * Si ((a + b * θ v) * (b⁻¹ * 2⁻¹)))) * h7 +
    (I.sin (θ v * 2⁻¹) * I.cos (θ v * 2⁻¹) * (a + b * θ v)⁻¹ * v⁻¹ * d⁻¹ * b⁻¹) * C.fn.half

theorem rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := -1
    have hb : b ≠ 0 := hcs

    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arccos (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm (by norm_num [c])))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arccos (c + d * v ^ 2)) * (2 * b)⁻¹
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arccos_neg_one_add h0 hd hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const ((2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne]
  · exact rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (cs := rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions)
      (fun env hc => by
        refine ⟨?_, fun h => (Complex.slitPlane_ne_zero h (by norm_num)).elim⟩
        simpa [rubi05_01_06Rule025OneOverSquareOfLinearInArccosOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, ConditionHoldsWithPowers,
          DefinedWithPowers, evalWithPowers] using hc)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

end OSR.Rubi

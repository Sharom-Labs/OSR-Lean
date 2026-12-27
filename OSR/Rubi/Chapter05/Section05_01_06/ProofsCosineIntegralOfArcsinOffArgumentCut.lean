module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.StatedRules014To025
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_04.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ExcludedPoints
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

def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:14"
  offCutComplex := [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "b") (.int 0)] }

def rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hz : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  obtain ⟨hc, hb0⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hz _ h1 (sub_eq_zero.mpr (Eq.symm hc))
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id
      (K.ne_zero _ _)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := d⁻¹ * (b⁻¹ * 2⁻¹)) e2 (by
      rfl))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -(b⁻¹ * 2⁻¹ * ((c * I.cos (a * (b⁻¹ * 2⁻¹)) - I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a
      + b * θ v) * (c * (b⁻¹ * 2⁻¹))) +
    (c * I.cos (a * (b⁻¹ * 2⁻¹)) + I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))))) * h7 +
    ((I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹ * d⁻¹ * b⁻¹ * 2⁻¹ * I.cos (a * (b⁻¹ *
        2⁻¹)) *
      (Ci ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))) + Si ((a + b * θ v) * (c * (b⁻¹ * 2⁻¹))))) * hc

theorem rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : ((env "c") ^ 2 = 1) ∧ env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := env "c"
    have hb : b ≠ 0 := hcs.2
    have hc0 : c ≠ 0 := fun h => by change env "c" = 0 at h; rw [h] at hcs; norm_num at hcs
    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm hcs.1))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (2 * b)⁻¹)
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]; ring
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one h0 hd hcs.1 hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const (c * (2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne, hc0]
  · exact rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule014OneOverLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (fun _ h => Complex.slitPlane_ne_zero h)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument : Expr := (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))))

/-- Only the pointwise domain of the cosine integral is needed. -/
def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut : CalculusRule := { rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate with
  id := "integration.rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.6 Miscellaneous inverse sine:23"
  offCutComplex := [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]
  conditions := [.eq (.pow (.var "c") (.int 2)) (.int 1), .ne (.var "b") (.int 0)] }

def rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads : List HeadSemantics := rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads

private theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (C : HalfPowerDerivativeLaws I P)
    (si : IntegralFunctionDerivativeLaws I ⟨"rubi1", "SinIntegral"⟩ Si I.sin DS)
    (ci : IntegralFunctionDerivativeLaws I ⟨"rubi1", "CosIntegral"⟩ Ci I.cos DC) (hDS : ∀ z, z ∈ DS)
    (hz : ∀ u, I.fnDefined .arcsin u → 1 - u ^ 2 ≠ 0)
    (hcut : ∀ u : 𝕜, P.powDefined u (1 / 2) ↔ u ∈ DC) :
    AntiderivativeHoldsForAllExponents I P "x" rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.body [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) [.var "x"])
      rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.result := by
  refine antiderivativeHoldsForAllExponents_excludedExpressionsNonzero.2 fun env hcs t hF => ?_
  simp only [ExcludedExpressionsNonzeroNear, definedWithPowers_undefinedOnBranchCutsOf hcut,
    evalWithPowers_undefinedOnBranchCutsOf] at hF ⊢
  have h02 := HalfAnglePairLaws.two_ne_zero_of_laws C
  simp [ExcludedExpressionsNonzeroNear, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, si.head,
    si.dom, ci.head, ci.dom, hDS, h02, K.pow_neg_one, K.pow_two,
    pow_four_eq K] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  simp only [mul_comm (c * (b⁻¹ * 2⁻¹))]
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0⟩ := hcs
  replace hc : c ^ 2 = 1 := by rcases hc with rfl | rfl <;> norm_num
  obtain ⟨⟨⟨ha, hi⟩, hcutNear⟩, hv⟩ := hF
  have hd : d ≠ 0 := by
    intro h
    have h1 := ha.self_of_nhds
    rw [h, zero_mul, add_zero] at h1
    exact hz _ h1 (sub_eq_zero.mpr (Eq.symm hc))
  have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one hv.self_of_nhds hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    C.root_eq_half_arcsin (r := -(2 * c * d * v ^ 2) + -(d ^ 2 * v ^ 4)) hc h (by linear_combination hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  have hD : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (b⁻¹ * 2⁻¹)) ∈ DC := by
    have he : (2 * b)⁻¹ = b⁻¹ * 2⁻¹ := by rw [mul_inv_rev]
    simpa only [he, mul_comm] using hcutNear.2
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsin (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [hv, H.eventually_p_ne_zero, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.hasDerivAt_cosIntegral_sinIntegral_linear (c := c) si ci hDS hb0 hc (H.hasDerivAt_linear_in_angle (a := a) (b := b)) rfl
    hu.self_of_nhds hD.self_of_nhds
  obtain ⟨e1, e2⟩ := C.hasDerivAt_shifted_trig_combinations_of_sign hc e1 e2
  have h := H.hasDerivAt_antiderivative_inv_sq (g := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹)))
      hu.self_of_nhds
    (hasDerivAt_const_mul_of_eq (l := c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)) e1 (by
      rfl))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.near, hv, hq, H.eventually_div_p_eq_mul_p_div] with v h3 h4 h5 h6
  have h7 : v * (I.cos (θ v * 2⁻¹) + -(c * I.sin (θ v * 2⁻¹)))⁻¹ = -(c * d⁻¹) * ((I.cos (θ v * 2⁻¹)
      + -(c * I.sin (θ v * 2⁻¹))) * v⁻¹) := by
    rw [h6, inv_neg_mul_of_sq_eq_one hc hd]
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 - ((b ^ 2)⁻¹ * 4⁻¹ *
    ((I.cos (a * (b⁻¹ * 2⁻¹)) + c * I.sin (a * (b⁻¹ * 2⁻¹))) * Ci ((a + b * θ v) * (c * (b⁻¹ *
        2⁻¹))) - (I.cos (a * (b⁻¹ * 2⁻¹)) - c * I.sin (a * (b⁻¹ * 2⁻¹))) * Si ((a + b * θ v) * (c *
        (b⁻¹ * 2⁻¹))))) * h7

theorem rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads
    rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads, Heads.sinIntegral,
      Heads.cosIntegral],
    fun E hE => ⟨?_, ⟨excludedPointsAreIsolated_var, ?_⟩⟩⟩
  · refine branchCutsAreThin_of_varying_bases (es := [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument]) fun env hc t ht hF e he => ?_
    have heq := List.mem_singleton.1 he
    subst e
    let C := HalfPowerDerivativeLaws.complex E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    have L := InterpretationLaws.complexWithHeads E
    have K := PowerDerivativeLaws.complexWithHeads E
    have hcs : ((env "c") ^ 2 = 1) ∧ env "b" ≠ 0 := by
      simpa [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed] using hc
    let a := env "a"
    let b := env "b"
    let d := env "d"
    let c : ℂ := env "c"
    have hb : b ≠ 0 := hcs.2
    have hc0 : c ≠ 0 := fun h => by change env "c" = 0 at h; rw [h] at hcs; norm_num at hcs
    have hn : ∀ᶠ v in 𝓝 t, I.fnDefined .arcsin (c + d * v ^ 2) := by
      have hn := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hv
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormNondegenerate, DefinedWithPowers, evalWithPowers, K.pow_two, Function.update_of_ne,
        Function.update_self] at hn
      exact hn.1
    have hd : d ≠ 0 := by
      intro h
      have h1 := hn.self_of_nhds
      rw [h, zero_mul, add_zero] at h1
      exact Complex.slitPlane_ne_zero h1 (sub_eq_zero.mpr (Eq.symm hcs.1))
    have hf : ∀ᶠ v in 𝓝 t, TermIsDefined I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument := by
      apply hn.mono
      intro v hv
      simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
        a, b, c, d, hb, hv, I]
    refine ⟨hf, ?_⟩
    let w (v : ℂ) := (a + b * I.fn .arcsin (c + d * v ^ 2)) * (c * (2 * b)⁻¹)
    have hEval (v : ℂ) : exprValue I (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument = w v := by
      simp [w, rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCutArgument, exprValue, Function.update_of_ne, Function.update_self, a, b, c, d, I]; ring
    have heval := funext hEval
    rw [heval]
    refine ⟨deriv w, ?_⟩
    apply nhdsWithin_le_nhds
    filter_upwards [hn.eventually_nhds, isOpen_ne.mem_nhds ht] with v hv h0
    have H := C.halfAnglePairLaws_arcsin_of_sq_eq_one h0 hd hcs.1 hv
    have hder := H.hasDerivAt_linear_in_angle (a := a) (b := b)
    have hder := hder.mul_const (c * (2 * b)⁻¹)
    rw [hder.deriv]
    refine ⟨hder, ?_⟩
    simp [hb, hd, h0, H.p_ne, H.q_ne, hc0]
  · exact rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (HalfPowerDerivativeLaws.complex E)
      (Section08_04.sinIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (Section08_04.cosIntegral_derivativeLaws_complex (hE.of_single_head (by simp [rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedFormAwayFromCosIntegralCut.heads,
          rubi05_01_06Rule023OneOverSquareOfLinearInArcsinOfQuadraticBinomialClosedForm.heads])))
      (fun _ => trivial)
      (fun _ h => Complex.slitPlane_ne_zero h)
      (fun _ => or_iff_left fun h => h.2.elim one_half_ne_int)

end OSR.Rubi

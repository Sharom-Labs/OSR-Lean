module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LawsWithHeads

import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Shift a logarithm power multiplied by a monomial, without selection tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev weightedLogArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- For n=0 the constant logarithm argument must be off the cut to use this chart over ℂ. -/
def weightedLogChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

/-- Over ℝ, only `m + 1` needs a condition; the source already forces `d ≠ 0`. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals"
    conditions := [.ne (.var "m") (.int (-1))]
    description := "Descend the weighted logarithm power whenever m is not -1" }

def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals"
    legacyId := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

/-- The corresponding rule on the complex logarithm chart. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.var "m") (.int (-1)), weightedLogChart]
    offCutComplex := [weightedLogArgument]
    description := "Shift the weighted logarithm power, without order tests" }

/-- The same reduction for the list copy. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests"
    legacyId := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

/-- Keep the denominator nonzero, with no order restriction on the powers. -/
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
    offCutComplex := [weightedLogArgument]
    description := "Shift the weighted logarithm power, without order tests" }

/-- The same reduction for the list copy. -/
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests : CalculusRule :=
  { rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests"
    legacyId := rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

/-- When the logarithm power is constant, integrate the monomial even across the logarithm cut. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower"
    shape := .antideriv
    result := .app2 .mul
      (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1)))
        (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln weightedLogArgument))) (.var "p")))
      (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))
    integrals := []
    conditions := [.ne (.var "m") (.int (-1)),
      .eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
    description := "Integrate the monomial times a constant logarithm power, also on the complex cut" }

def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower : CalculusRule :=
  { rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower with
    id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower"
    legacyId := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.legacyId
    provenance := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopy.provenance }

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem weighted_log_product_derivative (K : PowerDerivativeLaws I P) {U : 𝕜 → 𝕜}
    {d m g q t : 𝕜} (hU : HasDerivAt U (g * t⁻¹) t) (hq : P.powDefined (U t) q)
    (hM : P.powDefined (d * t) m) :
    HasDerivAt (fun v => P.pow (d * v) (m + 1) * P.pow (U v) q)
      (d * (m + 1) * (P.pow (d * t) m * P.pow (U t) q) +
        d * g * q * (P.pow (d * t) m * P.pow (U t) (q - 1))) t := by
  have hdt := K.ne_zero _ _ hM
  have hd := left_ne_zero_of_mul hdt
  have ht := right_ne_zero_of_mul hdt
  have hShift := K.defined_of_eq_add_int 1 (q := m + 1) hM (by simp)
  refine ((K.hasDerivAt_const_mul_pow_div hShift).fun_mul (hasDerivAt_pow_of_hasDerivAt K hU hq)).congr_deriv ?_
  rw [K.pow_sub_one _ (K.ne_zero _ _ hq), K.pow_add_one _ hdt]
  field_simp

local macro "weighted_log_simp" r:ident base:ident : tactic =>
  `(tactic| simp [$r:ident, $base:ident, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues, not_and_or] at *)

private theorem descend_weighted_log_power (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    let r := rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests
    ReductionHoldsForAllExponents I P r.x [.ne (.var "m") (.int (-1))] r.body r.result r.integrals := by
  dsimp only
  intro env hc t hF
  weighted_log_simp rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction
  obtain ⟨hm, ⟨hx, hl⟩, hp⟩ := hF
  have hM := hm.mono fun v h => K.defined_of_eq_add_int 1 (q := env "m" + 1) h (by simp)
  have hP := hp.mono fun v h => K.defined_of_eq_add_int (-1) (q := env "p" + -1) h (by simp)
  have hD := left_ne_zero_of_mul (K.ne_zero _ _ hm.self_of_nhds)
  have hM0 : env "m" + 1 ≠ 0 := by rwa [ne_eq, ← eq_neg_iff_add_eq_zero]
  simp only [K.pow_neg_one]
  refine ⟨⟨hm, ⟨hx, hl⟩, hP⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact ⟨⟨⟨hM, ⟨hx, hl⟩, hp⟩, Or.inl ⟨hD, hM0⟩⟩, Or.inl hM0⟩
  · have hU := deriv_add_ln_pow K L (env "a") (env "b") hx.self_of_nhds hl.self_of_nhds
    have hB := weighted_log_product_derivative K (g := env "b" * env "n") (t := t)
      (hU.congr_deriv (by ring)) hp.self_of_nhds hm.self_of_nhds
    rw [sub_eq_add_neg] at hB
    have h := (hB.mul_const (env "d" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "b" * env "n" * env "p" * (env "m" + 1)⁻¹)))
    refine hasDerivAt_congr_of_forall_eq h (fun v => by simp) ?_
    field_simp
    ring

private theorem ascend_weighted_log_power (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    let r := rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  intro env hc t hF
  weighted_log_simp rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReduction
  obtain ⟨hm, ⟨hx, hl⟩, hp⟩ := hF
  have hM := hm.mono fun v h => K.defined_of_eq_add_int 1 (q := env "m" + 1) h (by simp)
  have hP := hp.mono fun v h => K.defined_of_eq_add_int 1 (q := env "p" + 1) h (by simp)
  have hD := left_ne_zero_of_mul (K.ne_zero _ _ hm.self_of_nhds)
  simp only [K.pow_neg_one]
  refine ⟨⟨hm, ⟨hx, hl⟩, hP⟩, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · exact ⟨⟨⟨hM, ⟨hx, hl⟩, hP⟩, Or.inl ⟨⟨⟨hc.1.1, hD⟩, hc.1.2⟩, hc.2⟩⟩, Or.inl hc⟩
  · have hU := deriv_add_ln_pow K L (env "a") (env "b") hx.self_of_nhds hl.self_of_nhds
    have hB := weighted_log_product_derivative K (g := env "b" * env "n") (t := t)
      (hU.congr_deriv (by ring)) hP.self_of_nhds hm.self_of_nhds
    rw [add_sub_cancel_right] at hB
    have h := (hB.mul_const (env "b" * env "d" * env "n" * (env "p" + 1))⁻¹).add
      (hΦ.const_mul (-((env "m" + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹)))
    refine hasDerivAt_congr_of_forall_eq h (fun v => by simp) ?_
    have hDiv : (env "b" * env "d" * env "n" * (env "p" + 1))⁻¹ =
        (env "b" * env "n" * (env "p" + 1))⁻¹ * (env "d")⁻¹ := by
      rw [show env "b" * env "d" * env "n" * (env "p" + 1) =
        env "d" * (env "b" * env "n" * (env "p" + 1)) by ring, mul_inv_rev]
    rw [hDiv]
    have hc' : (env "b" * env "n" * (env "p" + 1)) * (env "b" * env "n" * (env "p" + 1))⁻¹ = 1 :=
      mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hc.1.1 hc.1.2) hc.2)
    have hd' := mul_inv_cancel₀ hD
    let W := P.pow (env "d" * t) (env "m")
    let U := env "a" + env "b" * I.ln (env "c" * P.pow t (env "n"))
    calc
      _ = ((env "b" * env "n" * (env "p" + 1)) * (env "b" * env "n" * (env "p" + 1))⁻¹) *
            (env "d" * (env "d")⁻¹) * (W * P.pow U (env "p")) +
          (env "d" * (env "d")⁻¹ - 1) * (env "m" + 1) * (env "b" * env "n" * (env "p" + 1))⁻¹ *
            (W * P.pow U (env "p" + 1)) := by dsimp [W, U]; ring
      _ = _ := by rw [hc', hd']; simp [W, U]

end
theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_off_all_cuts :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower.HoldsOffAllCuts .complex := by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction, weightedLogArgument,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc hF ⊢
  obtain ⟨hm, ⟨hx, hl⟩, hp⟩ := hF
  have K := PowerDerivativeLaws.complex
  have hM := hm.mono fun v h => K.defined_of_eq_add_int 1 (q := env "m" + 1) h (by simp)
  have hdt := K.ne_zero _ _ hm.self_of_nhds
  have hd := left_ne_zero_of_mul hdt
  have h0 : env "m" + 1 ≠ 0 := by simpa only [ne_eq, ← eq_neg_iff_add_eq_zero] using hc.1
  refine ⟨⟨⟨hM, ⟨hx, hl⟩, hp⟩, Or.inl ⟨hd, h0⟩⟩, ?_⟩
  let U := fun v : ℂ => env "a" + env "b" * FieldInterpretation.complex.ln (env "c" * PowerExtension.complex.pow v (env "n"))
  have hU (v : ℂ) : PowerExtension.complex.pow (U v) (env "p") = PowerExtension.complex.pow (U t) (env "p") := by
    rcases hc.2 with (hb | hn) | hp0
    · simp [U, hb]
    · simp [U, hn, PowerExtension.complex]
    · simp [U, hp0, PowerExtension.complex]
  have h := K.hasDerivAt_const_mul_pow_div hM.self_of_nhds
  rw [K.pow_add_one _ hdt] at h
  have h' := (h.mul_const (PowerExtension.complex.pow (U t) (env "p"))).mul_const (env "d" * (env "m" + 1))⁻¹
  refine hasDerivAt_congr_of_forall_eq h' (fun v => by rw [K.pow_neg_one]; simp only [← hU v]; rfl) ?_
  field_simp [right_ne_zero_of_mul hdt]
  rfl

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_complex :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_off_all_cuts


theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower_holds_complex :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_holds_off_all_cuts

private theorem weighted_log_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.body [weightedLogArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
    hF.mono fun _ h => h.2.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed])
  have harg : ∀ᶠ v in 𝓝 t, (env "c" * v ^ env "n") ≠ 0 := hF.mono fun _ h => h.2.1.2.2.2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) weightedLogArgument = env "c" * v ^ env "n" := by
    intro v
    simp [weightedLogArgument, evalWithPowers, PowerExtension.complexWithHeads]
  by_cases hN : env "n" = 0
  · have hC := (hcs env hc).resolve_left (not_not_intro hN)
    exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads : List HeadSemantics := []
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads : List HeadSemantics := []

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals_holds_real :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals.HoldsForAllExponents .real :=
  descend_weighted_log_power PowerDerivativeLaws.real LogDerivativeLaws.real

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsOffAllCutsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads])
  · refine fun E _ => weighted_log_cut_thin E _ fun env h => ?_
    have hc := h weightedLogChart (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests])
    simp [weightedLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed] at hc
    refine hc.imp_right fun h => ?_
    rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
    · exact hs
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim
  · intro E _ env hc
    exact descend_weighted_log_power (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E) env (fun c hm => hc c (by obtain rfl := List.mem_singleton.1 hm; exact List.mem_cons_self))

open OSR.Calculus in
/-- `rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.withConstantsOffCut with id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut" }

/-- The heads of `rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut`. -/
noncomputable def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTestsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads]) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals_holds_real :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals.HoldsForAllExponents .real :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals_holds_real

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_off_all_cuts :
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsOffAllCutsWithHeads rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .complex :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

open OSR.Calculus in
/-- `rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.withConstantsOffCut with id := "integration.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut" }

/-- The heads of `rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut`. -/
noncomputable def rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTestsWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads]) rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_off_all_cuts

def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads : List HeadSemantics := []
def rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads : List HeadSemantics := []

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads], fun E _ => ?_⟩
  exact ascend_weighted_log_power (PowerDerivativeLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts :
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsOffAllCutsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads])
  · refine fun E _ => weighted_log_cut_thin E _ fun env h => ?_
    have hc := h _ List.mem_cons_self
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc
    exact Or.inl hc.1.2
  · intro E _
    exact ascend_weighted_log_power (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E)

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_complex :
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests.heads .complex := .of_off_all_cuts (by decide) rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_real :
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .real :=
  rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_holds_complex :
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.HoldsForAllExponentsWithHeads rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests.heads .complex := .of_off_all_cuts (by decide) <|
  rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_off_all_cuts

/-- A point satisfying the conditions, with the integrand defined and off any listed complex cut. -/
def WeightedLogPowerInstance {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (r : CalculusRule) (env : String → 𝕜) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    DefinedWithPowers I P (Function.update env "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

/-- Parameters outside the left-out orders: `p=1/3`, `m=0` or `-1`. -/
def weightedLogOrderSample {𝕜 : Type} [Field 𝕜] (m : 𝕜) (k : String) : 𝕜 :=
  if k = "m" then m else if k = "p" then 1 / 3 else 1

local macro "weighted_log_instance" : tactic =>
  `(tactic| norm_num [WeightedLogPowerInstance, undefinedOnBranchCutsOf, weightedLogOrderSample,
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals,
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction,
    rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReduction,
    weightedLogArgument, weightedLogChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Expr.closed])

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals_instance :
    WeightedLogPowerInstance FieldInterpretation.real PowerExtension.real
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals (weightedLogOrderSample 0) := by
  weighted_log_instance

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals_instance :
    WeightedLogPowerInstance FieldInterpretation.real PowerExtension.real
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyAnyOrderOverReals (weightedLogOrderSample 0) :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals_instance

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests (weightedLogOrderSample 0) := by
  weighted_log_instance

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_instance :
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests (weightedLogOrderSample 0) :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    WeightedLogPowerInstance FieldInterpretation.real PowerExtension.real rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests (weightedLogOrderSample (-1)) ∧
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests (weightedLogOrderSample (-1)) := by
  constructor <;> weighted_log_instance

theorem rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests_instance :
    WeightedLogPowerInstance FieldInterpretation.real PowerExtension.real rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests (weightedLogOrderSample (-1)) ∧
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyWithoutOrderTests (weightedLogOrderSample (-1)) := by
  exact rubi03_01_02Rule006XPowerTimesPowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance

/-- A vanishing logarithm coefficient with its argument on the cut at the sample point. -/
def weightedLogConstantSample (k : String) : ℂ :=
  if k = "b" then 0 else if k = "c" then -1 else weightedLogOrderSample 0 k

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_instance :
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower weightedLogConstantSample := by
  simp [rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionAnyOrderOverReals, rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReduction,
    WeightedLogPowerInstance, weightedLogConstantSample, weightedLogOrderSample, undefinedOnBranchCutsOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff]

theorem rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower_instance :
    WeightedLogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionListCopyConstantLogPower weightedLogConstantSample :=
  rubi03_01_02Rule005XPowerTimesPowerOfLinearInLogOfXPowerReductionConstantLogPower_instance

end OSR.Rubi

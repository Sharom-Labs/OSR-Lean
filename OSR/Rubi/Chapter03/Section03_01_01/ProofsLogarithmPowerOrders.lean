module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter03.Section03_01_01.ProofsRules001To003OfPowerOfLinearInLogOfXPowerByReduction
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.LogarithmParts

@[expose] public section
noncomputable section

/-! # Integration by parts for `(a + b log(c x^n))^p`, without order tests -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- No restriction on the exponent is needed for the descending recurrence. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction with
    id := "integration.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := []
    description := "Reduce the logarithm power by one at every order" }

/-- Only the denominator must be nonzero in the ascending recurrence. -/
def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests : CalculusRule :=
  { rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate with
    id := "integration.rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests"
    conditions := [.ne (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
    description := "Increase the logarithm power by one whenever b n (p+1) is nonzero" }

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem log_power_product_derivative (K : PowerDerivativeLaws I P) {U : 𝕜 → 𝕜} {g q t : 𝕜}
    (hU : HasDerivAt U (g * t⁻¹) t) (hq : P.powDefined (U t) q) (ht : t ≠ 0) :
    HasDerivAt (fun v => v * P.pow (U v) q)
      (P.pow (U t) q + g * q * P.pow (U t) (q - 1)) t := by
  refine ((hasDerivAt_id' t).fun_mul (hasDerivAt_pow_of_hasDerivAt K hU hq)).congr_deriv ?_
  rw [K.pow_sub_one _ (K.ne_zero _ _ hq)]
  field_simp

local macro "log_reduction_simp" r:ident : tactic =>
  `(tactic| simp [$r:ident, rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction,
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests,

    Section03_01_01.aPlusBTimesLogOfCTimesXPowerN, Toolkit.variableExpression, Toolkit.variableX,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.logarithmExpression,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at *)

private theorem descending_log_power_reduction (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    let r := rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  dsimp only

  intro env _ t hF
  log_reduction_simp rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests
  obtain ⟨⟨hx, hl⟩, hp⟩ := hF
  have hShift := hp.mono fun v h => K.defined_of_eq_add_int (-1) (q := env "p" - 1) h (by simp [sub_eq_add_neg])
  refine ⟨⟨⟨hx, hl⟩, by simpa [sub_eq_add_neg] using hShift⟩, fun Φ hΦ => ⟨⟨⟨hx, hl⟩, hp⟩, ?_⟩⟩
  have hU := deriv_add_ln_pow K L (env "a") (env "b") hx.self_of_nhds hl.self_of_nhds
  have hD := log_power_product_derivative K (g := env "b" * env "n") (t := t) (hU.congr_deriv (by ring)) hp.self_of_nhds
    (K.ne_zero _ _ hx.self_of_nhds)
  refine hasDerivAt_congr_of_forall_eq (hD.add (hΦ.const_mul (-(env "b" * env "n" * env "p")))) ?_ ?_
  · intro v
    simp
  · rw [sub_eq_add_neg]
    ring

private theorem ascending_log_power_reduction (K : PowerDerivativeLaws I P) (L : LogDerivativeLaws I) :
    let r := rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests
    ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals := by
  dsimp only

  intro env hc t hF
  log_reduction_simp rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests
  obtain ⟨⟨hx, hl⟩, hp⟩ := hF
  have hShift := hp.mono fun v h => K.defined_of_eq_add_int (1) (q := env "p" + 1) h (by simp)
  simp only [K.pow_neg_one]
  refine ⟨⟨⟨hx, hl⟩, hShift⟩, fun Φ hΦ => ⟨⟨⟨⟨hx, hl⟩, hShift⟩, Or.inl hc⟩, ?_⟩⟩
  · have hU := deriv_add_ln_pow K L (env "a") (env "b") hx.self_of_nhds hl.self_of_nhds
    have hD := log_power_product_derivative K (g := env "b" * env "n") (t := t) (hU.congr_deriv (by ring)) hShift.self_of_nhds
      (K.ne_zero _ _ hx.self_of_nhds)
    rw [add_sub_cancel_right] at hD
    let C := (env "b" * env "n" * (env "p" + 1))⁻¹
    refine hasDerivAt_congr_of_forall_eq ((hD.mul_const C).add (hΦ.const_mul (-C))) ?_ ?_
    · intro v
      simp [C]
    · have hC : (env "b" * env "n" * (env "p" + 1)) * C = 1 :=
        mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero hc.1.1 hc.1.2) hc.2)
      linear_combination P.pow (env "a" + env "b" * I.ln (env "c" * P.pow t (env "n"))) (env "p") * hC


theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponents .real :=
  descending_log_power_reduction PowerDerivativeLaws.real LogDerivativeLaws.real

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests_holds_real :
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests.HoldsForAllExponents .real :=
  ascending_log_power_reduction PowerDerivativeLaws.real LogDerivativeLaws.real

abbrev logPowerArgument : Expr := .app2 .mul (.var "c") (.pow (.var "x") (.var "n"))

/-- When the argument is constant, allow the logarithm chart precisely if the constant is off the cut. -/
def logPowerChart : Condition := .or (.ne (.var "n") (.int 0))
  (.defined (.pow (.var "c") (.app2 .div (.int 1) (.int 2))))

/-- The descending recurrence on the complex logarithm chart. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut : CalculusRule :=
  { rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut"
    conditions := [logPowerChart]
    offCutComplex := [logPowerArgument] }

/-- The ascending recurrence on the complex logarithm chart. Nonzero n is already implied. -/
def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut : CalculusRule :=
  { rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut"
    offCutComplex := [logPowerArgument] }

def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads : List HeadSemantics := []
def rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads : List HeadSemantics := []

private theorem log_power_cut_thin (E : HeadInterpretation ℂ) (cs : List Condition)
    (hcs : ∀ env : String → ℂ,
      (∀ d ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env d) → env "n" ≠ 0 ∨ env "c" ∈ Complex.slitPlane) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs (.pow Section03_01_01.aPlusBTimesLogOfCTimesXPowerN (.var "p")) [logPowerArgument] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF d hd => ?_
  obtain rfl := List.mem_singleton.1 hd
  have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined v (env "n") :=
    hF.mono fun _ h => h.1.2.2.1.2.2.2.resolve_left (by simp [Expr.closed])
  have harg : ∀ᶠ v in 𝓝 t, (env "c" * v ^ env "n") ≠ 0 := hF.mono fun _ h => h.1.2.2.2
  refine ⟨hn.mono fun _ h => ⟨trivial, trivial, trivial, Or.inr h⟩, ?_⟩
  have heval : ∀ v, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) logPowerArgument = env "c" * v ^ env "n" := by
    intro v
    simp [logPowerArgument, evalWithPowers, PowerExtension.complexWithHeads]
  rcases hcs env hc with hN | hC
  · have hc0 : env "c" ≠ 0 := left_ne_zero_of_mul harg.self_of_nhds
    exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)
  · by_cases hN : env "n" = 0
    · exact Or.inr (Eventually.of_forall fun v => by simpa [heval, hN] using hC)
    · have hc0 := Complex.slitPlane_ne_zero hC
      exact Or.inl ((((HasNonzeroDerivativeNear.var t).pow hN hn).const_mul hc0).congr heval)

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_holds_off_all_cuts :
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.HoldsOffAllCutsWithHeads
      rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads])
  · refine fun E _ => log_power_cut_thin E _ fun env h => ?_
    have hc := h _ List.mem_cons_self
    simp [logPowerChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      PowerExtension.complexWithHeads, Expr.closed, one_half_ne_int] at hc
    refine hc.imp_right fun h => ?_
    rcases h with ⟨k, hk, _⟩ | hs | ⟨_, k, hk⟩
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact ((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)).elim
    · exact hs
    · exact (one_half_ne_int (𝕜 := ℂ) k (by rw [one_div]; exact hk)).elim
  · intro E _ env _
    exact descending_log_power_reduction (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E) env (by simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests])

open OSR.Calculus in
/-- `rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.withConstantsOffCut with id := "integration.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut" }

/-- The heads of `rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut`. -/
noncomputable def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads]) rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_holds_off_all_cuts

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_holds_complex :
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.HoldsForAllExponentsWithHeads
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads .complex := .of_off_all_cuts (by decide) <| by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning,
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut.heads])
  · refine fun E _ => log_power_cut_thin E _ fun env h => Or.inl ?_
    have hc := h _ List.mem_cons_self
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hc
    exact hc.1.2
  · intro E _
    exact ascending_log_power_reduction (InterpretationLaws.complex_away_from_log_cut E).pow
      (LogDerivativeLaws.complex_away_from_log_cut E)

/-- When the integrand is constant, including on the logarithm cut, its closed form is `x U^p`. -/
def rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand : CalculusRule :=
  { rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests with
    id := "integration.rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand"
    shape := .antideriv
    result := .app2 .mul (.var "x") (.pow Section03_01_01.aPlusBTimesLogOfCTimesXPowerN (.var "p"))
    integrals := []
    conditions := [.eq (.app2 .mul (.app2 .mul (.var "b") (.var "n")) (.var "p")) (.int 0)]
    description := "Integrate the constant logarithm power, including when its logarithm is on the complex cut" }

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand_holds_complex :
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" _ _ _
  intro env hc t hF
  log_reduction_simp rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand
  refine ⟨hF, ?_⟩
  simp only [PowerExtension.complex]
  rcases hc with (hb | hn) | hp
  · simpa [hb] using (hasDerivAt_id' t).mul_const (env "a" ^ env "p")
  · simpa [hn] using (hasDerivAt_id' t).mul_const ((env "a" + env "b" * FieldInterpretation.complex.ln (env "c")) ^ env "p")
  · simpa [hp] using hasDerivAt_id' t

/-- Point witness with the conditions and source domain, including any complex cut. -/
def LogPowerInstance {𝕜 : Type} [Field 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (r : CalculusRule) (env : String → 𝕜) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    DefinedWithPowers I P (Function.update env "x" 1) (undefinedOnBranchCutsOf r.body r.offCutComplex)

/-- Choose `p=1/3`, outside both of the old order/half-integrality tests. -/
def logPowerOrderSample {𝕜 : Type} [Field 𝕜] (k : String) : 𝕜 := if k = "p" then 1 / 3 else 1

/-- The descended expression is constant despite `log(-x)` crossing its cut at `x=1`. -/
def logPowerConstantSample (k : String) : ℂ :=
  if k = "b" then 0 else if k = "c" then -1 else logPowerOrderSample k

local macro "log_order_instance" : tactic =>
  `(tactic| norm_num [LogPowerInstance, undefinedOnBranchCutsOf, logPowerOrderSample, logPowerConstantSample,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut,
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand,
    rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReduction,
    rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionNondegenerate,
    Section03_01_01.aPlusBTimesLogOfCTimesXPowerN, Toolkit.variableExpression, Toolkit.variableX,
    Toolkit.sumExpression, Toolkit.productExpression, Toolkit.logarithmExpression,
    logPowerArgument, logPowerChart, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, FieldInterpretation.complex, PowerExtension.real, PowerExtension.complex,
    Complex.mem_slitPlane_iff, Expr.closed])

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    LogPowerInstance FieldInterpretation.real PowerExtension.real
      rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionWithoutOrderTests logPowerOrderSample := by
  log_order_instance

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests_instance :
    LogPowerInstance FieldInterpretation.real PowerExtension.real
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionWithoutOrderTests logPowerOrderSample := by
  log_order_instance

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_instance :
    LogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut logPowerOrderSample := by
  log_order_instance

theorem rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut_instance :
    LogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_01Rule003PowerOfLinearInLogOfXPowerReductionAnyOrderOffLogCut logPowerOrderSample := by
  log_order_instance

theorem rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand_instance :
    LogPowerInstance FieldInterpretation.complex PowerExtension.complex
      rubi03_01_01Rule002PowerOfLinearInLogOfXPowerReductionConstantIntegrand logPowerConstantSample := by
  log_order_instance

end OSR.Rubi

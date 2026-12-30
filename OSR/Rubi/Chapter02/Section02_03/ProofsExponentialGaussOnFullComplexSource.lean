module

public import OSR.Rubi.Chapter02.Section02_03.StatedRules058To068
public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.ConstantPrimitive
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Complex exponential binomials on unwrapped logarithmic phases -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev expGaussSource := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm
abbrev phaseMul (a b : Expr) : Expr := .app2 .mul a b
abbrev phaseAdd (a b : Expr) : Expr := .app2 .add a b
abbrev phaseDiv (a b : Expr) : Expr := .app2 .div a b
abbrev phaseLog (a : String) : Expr := .app1 .ln (.var a)
abbrev phaseExp (a : Expr) : Expr := .app1 .exp a

abbrev firstExpRate : Expr := phaseMul (phaseMul (.var "d") (.var "e")) (phaseLog "F")
abbrev otherExpRate : Expr := phaseMul (phaseMul (.var "g") (.var "h")) (phaseLog "G")
abbrev firstExpOffset : Expr := phaseMul (phaseMul (.var "c") (.var "e")) (phaseLog "F")
abbrev otherExpOffset : Expr := phaseMul (phaseMul (.var "f") (.var "h")) (phaseLog "G")
abbrev expPhase (offset rate : Expr) : Expr := phaseAdd offset (phaseMul rate (.var "x"))
abbrev expOtherPhase (offset rate offset' rate' : Expr) : Expr :=
  phaseAdd offset' (phaseMul (phaseDiv rate' rate) (.app2 .sub (.var "x") offset))
abbrev expBinomialPhaseBody (a b : Expr) : Expr :=
  phaseMul (phaseExp b) (.pow (phaseAdd (.var "a") (phaseMul (.var "b") (phaseExp a))) (.var "p"))

/-- Change to an unwrapped logarithmic phase, not to its exponential.
The residual binomial stays on the same local domain at the new coordinate. -/
def expBinomialOnLogPhase (parent : CalculusRule) (offset rate H : Expr) (suffix : String) : CalculusRule :=
  { parent with
    id := parent.id ++ suffix, shape := .antiderivSubst, x := "x"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
    conditions := [.ne rate (.int 0)], offCutComplex := []
    result := phaseMul (phaseDiv (.int 1) rate) (.var "I1")
    integrals := [("I1", H)]
    substs := [("I1", expPhase offset rate)] }

abbrev firstPhaseResidual : Expr := expBinomialPhaseBody (.var "x")
  (expOtherPhase firstExpOffset firstExpRate otherExpOffset otherExpRate)
abbrev otherPhaseResidual : Expr := expBinomialPhaseBody
  (expOtherPhase otherExpOffset otherExpRate firstExpOffset firstExpRate) (.var "x")

def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase : CalculusRule :=
  expBinomialOnLogPhase rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm firstExpOffset firstExpRate firstPhaseResidual "OnFirstLogPhase"

def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase : CalculusRule :=
  expBinomialOnLogPhase rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm otherExpOffset otherExpRate otherPhaseResidual "OnOtherLogPhase"

private theorem log_phase_value (a b d x B : ℂ) (hB : B ≠ 0) :
    B ^ (b * (a + d * x)) = Complex.exp (a * b * Complex.log B + d * b * Complex.log B * x) := by
  rw [Complex.cpow_def_of_ne_zero hB]
  congr 1
  ring

private theorem exp_phase_other (u s v t x : ℂ) (hs : s ≠ 0) :
    v + t / s * (u + s * x - u) = v + t * x := by
  field_simp
  ring

local notation "D" => HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex ["x", "I1"]
local notation "V" => evalWithPowers FieldInterpretation.complex PowerExtension.complex

abbrev pickPhase (first : Bool) (a b : Expr) : Expr := if first then a else b

private theorem exp_source_phase_transport (first : Bool) (env : String → ℂ) (x : ℂ)
    (hF : D (Function.update env "x" x) expGaussSource.body)
    (hs : V env (pickPhase first firstExpRate otherExpRate) ≠ 0) :
    let offset := pickPhase first firstExpOffset otherExpOffset
    let rate := pickPhase first firstExpRate otherExpRate
    let y := V (Function.update env "x" x) (expPhase offset rate)
    let H := pickPhase first firstPhaseResidual otherPhaseResidual
    D (Function.update env "x" y) H ∧ V (Function.update env "x" y) H = V (Function.update env "x" x) expGaussSource.body := by
  let u := V env firstExpOffset
  let s := V env firstExpRate
  let v := V env otherExpOffset
  let t := V env otherExpRate
  have hF' : env "G" ≠ 0 ∧ env "F" ≠ 0 ∧
      PowerExtension.complex.powDefined
        (env "a" + env "b" * (env "F") ^ (env "e" * (env "c" + env "d" * x))) (env "p") := by
    simpa [expGaussSource, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, HasValueOffCuts,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, Function.update,
      evalWithPowers, PowerExtension.complex] using hF
  have ha : env "F" ^ (env "e" * (env "c" + env "d" * x)) = Complex.exp (u + s * x) :=
    log_phase_value _ _ _ _ _ hF'.2.1
  have hb : env "G" ^ (env "h" * (env "f" + env "g" * x)) = Complex.exp (v + t * x) :=
    log_phase_value _ _ _ _ _ hF'.1
  cases first
  · have hv := exp_phase_other v t u s x hs
    have hD : D (Function.update env "x" (v + t * x)) otherPhaseResidual := by
      simp [otherPhaseResidual, expBinomialPhaseBody, expOtherPhase, phaseMul, phaseAdd, phaseDiv, phaseExp,
        firstExpOffset, firstExpRate, otherExpOffset, otherExpRate, phaseLog, HasValueOffCuts,
        Expr.variesWith, Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.complex,
        hF'.1, hF'.2.1]
      refine ⟨?_, ?_⟩
      · simpa [pickPhase, t, evalWithPowers, FieldInterpretation.complex, mul_ne_zero_iff] using hs
      · change PowerExtension.complex.powDefined
          (env "a" + env "b" * Complex.exp (u + s / t * (v + t * x - v))) (env "p")
        rw [hv, ← ha]
        exact hF'.2.2
    refine ⟨hD, ?_⟩
    change Complex.exp (v + t * x) * (env "a" + env "b" * Complex.exp (u + s / t * (v + t * x - v))) ^ env "p" = _
    rw [hv, ← ha, ← hb]
    rfl
  · have hv := exp_phase_other u s v t x hs
    have hD : D (Function.update env "x" (u + s * x)) firstPhaseResidual := by
      simp [firstPhaseResidual, expBinomialPhaseBody, expOtherPhase, phaseMul, phaseAdd, phaseDiv, phaseExp,
        firstExpOffset, firstExpRate, otherExpOffset, otherExpRate, phaseLog, HasValueOffCuts,
        Expr.variesWith, Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.complex,
        hF'.1, hF'.2.1]
      refine ⟨?_, ?_⟩
      · simpa [pickPhase, s, evalWithPowers, FieldInterpretation.complex, mul_ne_zero_iff] using hs
      · change PowerExtension.complex.powDefined (env "a" + env "b" * Complex.exp (u + s * x)) (env "p")
        rw [← ha]
        exact hF'.2.2
    refine ⟨hD, ?_⟩
    change Complex.exp (v + t / s * (u + s * x - u)) * (env "a" + env "b" * Complex.exp (u + s * x)) ^ env "p" = _
    rw [hv, ← ha, ← hb]
    rfl

private theorem exp_binomial_on_log_phase (first : Bool) (suffix : String) :
    (expBinomialOnLogPhase expGaussSource (pickPhase first firstExpOffset otherExpOffset)
      (pickPhase first firstExpRate otherExpRate)
      (pickPhase first firstPhaseResidual otherPhaseResidual) suffix).HoldsForAllExponents .complex := by
  let offset := pickPhase first firstExpOffset otherExpOffset
  let rate := pickPhase first firstExpRate otherExpRate
  let H := pickPhase first firstPhaseResidual otherPhaseResidual
  let r := expBinomialOnLogPhase expGaussSource offset rate H suffix
  let g := expPhase offset rate
  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex D
    (ConditionHoldsWithPrincipalValues _ _ .complex) r.body
  simp only [CalculusRule.HoldsOnDomain, r,
    expBinomialOnLogPhase]
  intro env hc q hF
  let u := V env offset
  let s := V env rate
  let y := fun x : ℂ => u + s * x
  have hr := hc _ (List.mem_singleton_self _)
  have hs : s ≠ 0 := by
    simpa [s, evalWithPowers] using hr.2.2
  have hd : HasStrictDerivAt y s q := by
    simpa [y] using (hasStrictDerivAt_id q).const_mul s |>.const_add u
  have hy : ∀ x, substitutedValueAtWithPowers FieldInterpretation.complex PowerExtension.complex env
      [("I1", g)] "x" "I1" x = y x := by
    intro x
    cases first <;>
      simp [substitutedValueAtWithPowers, g, y, u, s, offset, rate, pickPhase, evalWithPowers, Function.update]
  have hval : ∀ᶠ x in 𝓝 q, D (Function.update env "x" (y x)) H ∧
      V (Function.update env "x" (y x)) H = V (Function.update env "x" x) expGaussSource.body := by
    filter_upwards [hF] with x hx
    have hv := exp_source_phase_transport first env x hx hs
    cases first <;>
      simpa [y, u, s, H, offset, rate, pickPhase, evalWithPowers, Function.update] using hv
  have hDg (x : ℂ) : D (Function.update env "x" x) g := by
    cases first <;>
      simpa [rate, offset, pickPhase, g, HasValueOffCuts, evalWithPowers, Function.update] using hr.1
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl : i = ("I1", H) := List.mem_singleton.1 hi
    change (∀ᶠ v in 𝓝 q, ∀ g', [("I1", g)].lookup "I1" = some g' → D (Function.update env "x" v) g') ∧
      ∀ᶠ w in 𝓝 (substitutedValueAtWithPowers _ _ env [("I1", g)] "x" "I1" q), D (Function.update env "x" w) H
    refine ⟨Eventually.of_forall fun x g' hg' => ?_, ?_⟩
    · obtain rfl : g = g' := by simpa using hg'
      exact hDg x
    · rw [hy q, ← hd.map_nhds_eq hs]
      exact hval.mono fun x hx => hx.1
  · intro Φ hΦ
    have hΦ' := hΦ ("I1", H) (List.mem_singleton_self _)
    change HasDerivAt (Φ "I1") (V (Function.update env "x" (substitutedValueAtWithPowers _ _ env [("I1", g)] "x" "I1" q)) H)
      (substitutedValueAtWithPowers _ _ env [("I1", g)] "x" "I1" q) at hΦ'
    rw [hy q] at hΦ'
    refine ⟨Eventually.of_forall fun x => ?_, ?_⟩
    · cases first <;> (
        have hf := hr.1.2.2
        simp [rate, pickPhase, phaseDiv, phaseMul, HasValueOffCuts, evalWithPowers, Function.update,
          assignmentWithSubstitutedIntegralValuesWithPowers, hf]
        refine ⟨hf, ?_⟩
        simpa [s, rate, pickPhase, evalWithPowers, mul_ne_zero_iff] using hs)
    · have h := ((hΦ'.comp q hd.hasDerivAt).const_mul (1 / s))
      rw [show 1 / s * (V (Function.update env "x" (y q)) H * s) = V (Function.update env "x" (y q)) H by field_simp] at h
      have he : V (Function.update env "x" (y q)) H = V (Function.update env "x" q) expGaussSource.body :=
        hval.self_of_nhds.2
      rw [he] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      cases first <;>
        simp [phaseDiv, phaseMul, evalWithPowers, Function.update, y, u, s, offset, rate, pickPhase,
          assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase_holds_complex :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase.HoldsForAllExponents .complex :=
  exp_binomial_on_log_phase true _

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase_holds_complex :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase.HoldsForAllExponents .complex :=
  exp_binomial_on_log_phase false _

/-- When both exponential rates vanish, the unchanged source is constant. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue : CalculusRule :=
  { rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm with
    id := expGaussSource.id ++ "AtStationaryValue", x := "x", offCutComplex := []
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
    conditions := [.eq firstExpRate (.int 0), .eq otherExpRate (.int 0)]
    result := phaseMul (.var "x") expGaussSource.body }

theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue_holds_complex :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue.HoldsForAllExponents .complex := by
  let r := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue
  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex
    (HasValueOffCuts _ _ .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ .complex) r.body
  apply holds_constant_body_primitive rfl
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v t
    have h₁ := hc (.eq firstExpRate (.int 0)) (List.mem_cons_self ..)
    have h₂ := hc (.eq otherExpRate (.int 0)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hf : env "F" ≠ 0 := h₁.1.2.2
    have hg : env "G" ≠ 0 := h₂.1.2.2
    have hf0 : env "d" * env "e" * Complex.log (env "F") = 0 := by
      simpa [evalWithPowers, FieldInterpretation.complex] using h₁.2.2
    have hg0 : env "g" * env "h" * Complex.log (env "G") = 0 := by
      simpa [evalWithPowers, FieldInterpretation.complex] using h₂.2.2
    have hv (v : ℂ) : V (Function.update env "x" v) r.body =
        Complex.exp (env "f" * env "h" * Complex.log (env "G")) *
          (env "a" + env "b" * Complex.exp (env "c" * env "e" * Complex.log (env "F"))) ^ env "p" := by
      simp [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue, expGaussSource,
        rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, evalWithPowers, Function.update,
        PowerExtension.complex, log_phase_value _ _ _ _ _ hf, log_phase_value _ _ _ _ _ hg,
        hf0, hg0]
    exact (hv v).trans (hv t).symm
  · intro env v
    simp [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue, evalWithPowers]

private def zeroRateSample (p : ℂ) (s : String) : ℂ :=
  if s = "p" then p else if s = "F" then 2 else if s = "c" then 0 else 1

private theorem eventually_one_add_cpow_two_slit :
    ∀ᶠ v : ℂ in 𝓝 0, 1 + (2 : ℂ) ^ v ∈ Complex.slitPlane := by
  have hc : Continuous (fun v : ℂ => 1 + Complex.exp (Complex.log 2 * v)) := by fun_prop
  have hslit : (1 + Complex.exp (Complex.log 2 * 0) : ℂ) ∈ Complex.slitPlane := by
    norm_num [Complex.mem_slitPlane_iff]
  simpa only [Complex.cpow_def_of_ne_zero (show (2 : ℂ) ≠ 0 by norm_num), Complex.mem_slitPlane_iff] using
    hc.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hslit)

local macro "zero_rate" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, zeroRateSample, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Function.update, intValue?_eq_some_iff, Complex.cpow_neg_one,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.args])

/-- The printed test accepts a negative integer order or a positive intercept. -/
def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted : CalculusRule :=
  { rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm with
    id := "integration.rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:51"
    conditions := [.or (.int (.var "p")) (.gt (.var "a") (.int 0)),
      .or (.gt (.int 0) (.var "p")) (.gt (.var "a") (.int 0))]
    offCutComplex := [] }

def rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.heads : List HeadSemantics := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads

private theorem zero_rate_sample_in_source (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).SourceAt
      rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted (zeroRateSample (-1)) 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> zero_rate [CoverageReading.complex, zeroRateSample]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, CoverageReading.complex, Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)

/-- At `G=1` the written prefactor has zero divisor on a regular source interval. -/
theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex :
    ¬ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hr := (h.2 E hE).2.2
  change rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsOnDomain _ _ _ _ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.body at hr
  have hs := zero_rate_sample_in_source E
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted) rfl (zeroRateSample (-1)) 0 hs.1 hs.2 ?_ hr
  · zero_rate [CoverageReading.complex, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm]


private def lowerParameterSample (k : String) : ℂ :=
  if k = "g" ∨ k = "p" then -1 else if k = "F" ∨ k = "G" then 2
  else if k = "c" ∨ k = "f" then 0 else 1

/-- At `F=G=2`, `g=-1`, and the other slopes equal to one, the written
Gauss parameters are `(1,-1;0)` on a regular neighborhood of zero. -/
theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted_not_holds_complex_at_lower_parameter_zero :
    ¬ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.heads .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have H := (h.2 E hE).2.2
  let r := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted
  have hh : Heads.hypergeometric2F1 ∈ rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads := by
    simp [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm.heads]
  have hdom (a b c z : ℂ) : E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z : ℂ => 1 - z ∈ Complex.slitPlane) a b c z :=
    (Hypergeometric2F1DerivativeLaws.complex hh hE).dom a b c z
  have hlog : Complex.log (2 : ℂ) ≠ 0 := by
    intro hz
    have he := Complex.exp_log (show (2 : ℂ) ≠ 0 by norm_num)
    rw [hz, Complex.exp_zero] at he
    norm_num at he
  have hβ : (-Complex.log (2 : ℂ)) * (Complex.log 2)⁻¹ = -1 := by
    rw [neg_mul, mul_inv_cancel₀ hlog]
  have hbad : ∀ z : ℂ, ¬ Hypergeometric2F1Domain
      (fun z : ℂ => 1 - z ∈ Complex.slitPlane) 1 (-1) 0 z := by
    intro z hz
    rcases hz with ⟨_, hn, _⟩ | ⟨he, _, _⟩
    · exact hn ⟨1, by norm_num⟩
    · norm_num at he
  change r.HoldsOnDomain _ _ _ _ r.body at H
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl lowerParameterSample 0 ?_ ?_ ?_ H
  · intro c hc
    simp only [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> zero_rate [lowerParameterSample]
  · filter_upwards [eventually_one_add_cpow_two_slit] with w hw
    zero_rate [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, lowerParameterSample,
      Complex.mem_slitPlane_iff, hw]
    exact Or.inl (by simpa [Complex.mem_slitPlane_iff] using hw)
  · zero_rate [r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, lowerParameterSample,
      hdom, hβ, hbad, hlog]


/-- Use either nonzero rate as an unwrapped phase. When both vanish the
stationary primitive applies. These cases do not ask for values of Gauss's
function or move a fractional power through a logarithmic wrap. -/
theorem rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted_covered_by_variants_complex :
    rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.CoveredByVariants rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.heads
      [rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue,
       rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase,
       rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase] .complex := by
  let r := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted
  let z := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAtStationaryValue
  let a := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase
  let b := rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnOtherLogPhase
  refine ⟨by simp, by decide, ?_, ?_⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex
      rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted.heads hypergeometric2F1_allHeadsHaveMeaning_complex
    exact ⟨E, zeroRateSample (-1), 0, hE, zero_rate_sample_in_source E⟩
  · intro E _ env x hx
    have hAt (y : ℂ) (hy : (CoverageReading.complex E).defined r (Function.update env "x" y) r.body) :
        env "G" ≠ 0 ∧ env "F" ≠ 0 := by
      simp [CoverageReading.complex, r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted,
        rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, HasValueOffCuts, PrincipalDomain.complex, Expr.variesWith,
        Expr.varList, Expr.closed, Function.update] at hy
      exact ⟨hy.1, hy.2.1⟩
    have hConst := hAt x hx.2.self_of_nhds
    let d := env "d" * env "e" * Complex.log (env "F")
    let g := env "g" * env "h" * Complex.log (env "G")
    have hDom : ∀ᶠ y in 𝓝 x, (CoverageReading.complex E).defined a (Function.update env "x" y) r.body := by
      filter_upwards [hx.2] with y hy
      simpa [a, r, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormOnFirstLogPhase, expBinomialOnLogPhase,
        rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedFormAsPrinted, rubi02_03Rule058ExpTimesPowerOfLinearInExpClosedForm, expGaussSource,
        CoverageReading.complex, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
        undefinedAtZerosOf, undefinedOnBranchCutsOf, HasValueOffCuts, Expr.variesWith, Expr.varList] using hy
    by_cases hd : d = 0
    · by_cases hg : g = 0
      · refine ⟨z, List.mem_cons_self, ?_, hx.2⟩
        intro c hc
        change c ∈ [.eq firstExpRate (.int 0), .eq otherExpRate (.int 0)] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
            evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hConst.2, d] using hd
        · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
            evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hConst.1, g] using hg
      · refine ⟨b, by simp [b], ?_, hDom⟩
        intro c hc
        obtain rfl := List.mem_singleton.1 hc
        simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
          evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hConst.1, g] using hg
    · refine ⟨a, by simp [a], ?_, hDom⟩
      intro c hc
      obtain rfl := List.mem_singleton.1 hc
      simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
        evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hConst.2, d] using hd

end OSR.Rubi

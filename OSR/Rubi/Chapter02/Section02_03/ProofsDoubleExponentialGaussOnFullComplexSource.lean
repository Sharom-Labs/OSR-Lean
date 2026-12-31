module

public import OSR.Rubi.Chapter02.Section02_03.ProofsExponentialGaussOnFullComplexSource
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.ConstantPrimitive

@[expose] public noncomputable section

/-! # Double exponential Gauss integrals in logarithmic phase coordinates -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev doubleGaussSource := rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm
abbrev thirdExpRate := phaseMul (phaseMul (.var "s") (.var "t")) (phaseLog "H")
abbrev thirdExpOffset := phaseMul (phaseMul (.var "r") (.var "t")) (phaseLog "H")
abbrev outerExpRate := phaseAdd otherExpRate thirdExpRate
abbrev outerExpOffset := phaseAdd otherExpOffset thirdExpOffset

abbrev doubleFirstResidual := expBinomialPhaseBody (.var "x")
  (expOtherPhase firstExpOffset firstExpRate outerExpOffset outerExpRate)
abbrev doubleOuterResidual := expBinomialPhaseBody
  (expOtherPhase outerExpOffset outerExpRate firstExpOffset firstExpRate) (.var "x")

/-- Use the logarithmic phase of the binomial or of the combined exterior
exponential as an affine coordinate. No logarithm of a moving value is taken. -/
def doubleGaussPhase (parent : CalculusRule) (offset rate H : Expr) (suffix : String) : CalculusRule :=
  { parent with
    id := parent.id ++ suffix, shape := .antiderivSubst, x := "x"
    conditions := [.ne rate (.int 0)], offCutComplex := []
    result := phaseMul (phaseDiv (.int 1) rate) (.var "I1")
    integrals := [("I1", H)]
    substs := [("I1", expPhase offset rate)] }

local notation "D" => HasValueOffCuts FieldInterpretation.complex PowerExtension.complex PrincipalDomain.complex ["x", "I1"]
local notation "V" => evalWithPowers FieldInterpretation.complex PowerExtension.complex

private theorem log_phase (a b d x B : ℂ) (hB : B ≠ 0) :
    B ^ (b * (a + d * x)) = Complex.exp (a * b * Complex.log B + d * b * Complex.log B * x) := by
  rw [Complex.cpow_def_of_ne_zero hB]
  congr 1
  ring

private theorem exp_phase_inverse (u s v t x : ℂ) (hs : s ≠ 0) :
    v + t / s * (u + s * x - u) = v + t * x := by
  field_simp
  ring

private theorem double_gauss_phase_transport (first : Bool) (env : String → ℂ) (x : ℂ)
    (hF : D (Function.update env "x" x) doubleGaussSource.body)
    (hs : V env (pickPhase first firstExpRate outerExpRate) ≠ 0) :
    let offset := pickPhase first firstExpOffset outerExpOffset
    let rate := pickPhase first firstExpRate outerExpRate
    let y := V (Function.update env "x" x) (expPhase offset rate)
    let H := pickPhase first doubleFirstResidual doubleOuterResidual
    D (Function.update env "x" y) H ∧ V (Function.update env "x" y) H = V (Function.update env "x" x) doubleGaussSource.body := by
  let u := V env firstExpOffset
  let s := V env firstExpRate
  let v := V env outerExpOffset
  let t := V env outerExpRate
  have hF' : (env "G" ≠ 0 ∧ env "H" ≠ 0) ∧ env "F" ≠ 0 ∧
      PowerExtension.complex.powDefined
        (env "a" + env "b" * (env "F") ^ (env "e" * (env "c" + env "d" * x))) (env "p") := by
    simpa [doubleGaussSource, rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm, HasValueOffCuts,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, Function.update,
      evalWithPowers, PowerExtension.complex] using hF
  have ha : env "F" ^ (env "e" * (env "c" + env "d" * x)) = Complex.exp (u + s * x) :=
    log_phase _ _ _ _ _ hF'.2.1
  have hb : env "G" ^ (env "h" * (env "f" + env "g" * x)) *
      env "H" ^ (env "t" * (env "r" + env "s" * x)) = Complex.exp (v + t * x) := by
    rw [log_phase _ _ _ _ _ hF'.1.1, log_phase _ _ _ _ _ hF'.1.2, ← Complex.exp_add]
    congr 1
    simp only [v, t, evalWithPowers, FieldInterpretation.complex]
    ring
  cases first
  · have hv := exp_phase_inverse v t u s x hs
    have hD : D (Function.update env "x" (v + t * x)) doubleOuterResidual := by
      simp [doubleOuterResidual, expBinomialPhaseBody, expOtherPhase, HasValueOffCuts,
        Expr.variesWith, Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.complex,
        hF'.1.1, hF'.1.2, hF'.2.1]
      refine ⟨?_, ?_⟩
      · exact hs
      · change PowerExtension.complex.powDefined
          (env "a" + env "b" * Complex.exp (u + s / t * (v + t * x - v))) (env "p")
        rw [hv, ← ha]
        exact hF'.2.2
    refine ⟨hD, ?_⟩
    change Complex.exp (v + t * x) * (env "a" + env "b" * Complex.exp (u + s / t * (v + t * x - v))) ^ env "p" = _
    rw [hv, ← ha, ← hb]
    rfl
  · have hv := exp_phase_inverse u s v t x hs
    have hD : D (Function.update env "x" (u + s * x)) doubleFirstResidual := by
      simp [doubleFirstResidual, expBinomialPhaseBody, expOtherPhase, HasValueOffCuts,
        Expr.variesWith, Expr.varList, Expr.closed, Function.update, evalWithPowers, FieldInterpretation.complex,
        hF'.1.1, hF'.1.2, hF'.2.1]
      refine ⟨?_, ?_⟩
      · simpa [pickPhase, s, evalWithPowers, FieldInterpretation.complex, mul_ne_zero_iff] using hs
      · change PowerExtension.complex.powDefined (env "a" + env "b" * Complex.exp (u + s * x)) (env "p")
        rw [← ha]
        exact hF'.2.2
    refine ⟨hD, ?_⟩
    change Complex.exp (v + t / s * (u + s * x - u)) * (env "a" + env "b" * Complex.exp (u + s * x)) ^ env "p" = _
    rw [hv, ← ha, ← hb]
    rfl

private theorem double_gauss_on_phase (r₀ : CalculusRule)
    (hb : r₀.body = doubleGaussSource.body) (first : Bool) (suffix : String) :
    (doubleGaussPhase r₀ (pickPhase first firstExpOffset outerExpOffset)
      (pickPhase first firstExpRate outerExpRate)
      (pickPhase first doubleFirstResidual doubleOuterResidual) suffix).HoldsForAllExponents .complex := by
  let offset := pickPhase first firstExpOffset outerExpOffset
  let rate := pickPhase first firstExpRate outerExpRate
  let H := pickPhase first doubleFirstResidual doubleOuterResidual
  let r := doubleGaussPhase r₀ offset rate H suffix
  let g := expPhase offset rate
  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex D
    (ConditionHoldsWithPrincipalValues _ _ .complex) r.body
  simp only [CalculusRule.HoldsOnDomain, r,
    doubleGaussPhase, hb]
  intro env hc q hF
  let u := V env offset
  let s := V env rate
  let y := fun x : ℂ => u + s * x
  have hr := hc _ (List.mem_cons_self ..)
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
      V (Function.update env "x" (y x)) H = V (Function.update env "x" x) doubleGaussSource.body := by
    filter_upwards [hF] with x hx
    have hv := double_gauss_phase_transport first env x hx hs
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
    · cases first <;>
        simpa [rate, pickPhase, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, Function.update,
          assignmentWithSubstitutedIntegralValuesWithPowers] using hr
    · have h := ((hΦ'.comp q hd.hasDerivAt).const_mul (1 / s))
      rw [show 1 / s * (V (Function.update env "x" (y q)) H * s) = V (Function.update env "x" (y q)) H by field_simp] at h
      have he : V (Function.update env "x" (y q)) H = V (Function.update env "x" q) doubleGaussSource.body :=
        hval.self_of_nhds.2
      rw [he] at h
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
      cases first <;>
        simp [phaseDiv, phaseMul, evalWithPowers, Function.update, y, u, s, offset, rate, pickPhase,
          assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]

/-- The integrand is locally constant when both phase rates vanish, including
cancellation between the two exterior rates. -/
def doubleGaussStationary (parent : CalculusRule) : CalculusRule :=
  { parent with
    id := parent.id ++ "AtStationaryValue", x := "x", offCutComplex := []
    conditions := [.eq firstExpRate (.int 0), .eq outerExpRate (.int 0)]
    result := phaseMul (.var "x") parent.body }

private theorem double_gauss_stationary (parent : CalculusRule) (hb : parent.body = doubleGaussSource.body)
    (hshape : parent.shape = .antideriv) :
    (doubleGaussStationary parent).HoldsForAllExponents .complex := by
  let r := doubleGaussStationary parent
  change r.HoldsOnDomain FieldInterpretation.complex PowerExtension.complex
    (HasValueOffCuts _ _ .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues _ _ .complex) r.body
  apply holds_constant_body_primitive (r := r) hshape
  · exact fun _ _ h => ⟨trivial, h⟩
  · intro env hc v w
    have h₁ := hc (.eq firstExpRate (.int 0)) (List.mem_cons_self ..)
    have h₂ := hc (.eq outerExpRate (.int 0)) (List.mem_cons_of_mem _ (List.mem_singleton_self _))
    have hf : env "F" ≠ 0 := h₁.1.2.2
    have hg : env "G" ≠ 0 := h₂.1.1.2.2
    have hh : env "H" ≠ 0 := h₂.1.2.2.2
    have hf0 : V env firstExpRate = 0 := by simpa only [evalWithPowers, FieldInterpretation.complex, Int.cast_zero] using h₁.2.2
    have ho0 : V env outerExpRate = 0 := by simpa only [evalWithPowers, FieldInterpretation.complex, Int.cast_zero] using h₂.2.2
    have hv (v : ℂ) : V (Function.update env "x" v) r.body =
        Complex.exp (V env outerExpOffset) * (env "a" + env "b" * Complex.exp (V env firstExpOffset)) ^ env "p" := by
      change V (Function.update env "x" v) parent.body = _
      rw [hb]
      change (env "G" ^ (env "h" * (env "f" + env "g" * v)) *
        env "H" ^ (env "t" * (env "r" + env "s" * v))) *
        (env "a" + env "b" * env "F" ^ (env "e" * (env "c" + env "d" * v))) ^ env "p" = _
      rw [log_phase _ _ _ _ _ hf, log_phase _ _ _ _ _ hg, log_phase _ _ _ _ _ hh, ← Complex.exp_add]
      have he : env "f" * env "h" * Complex.log (env "G") + env "g" * env "h" * Complex.log (env "G") * v +
          (env "r" * env "t" * Complex.log (env "H") + env "s" * env "t" * Complex.log (env "H") * v) =
          V env outerExpOffset + V env outerExpRate * v := by
        simp only [evalWithPowers, FieldInterpretation.complex]
        ring
      rw [he, ho0, zero_mul, add_zero]
      change _ * (env "a" + env "b" * Complex.exp (V env firstExpOffset + V env firstExpRate * v)) ^ env "p" = _
      simp only [hf0, zero_mul, add_zero]
    exact (hv v).trans (hv w).symm
  · intro env v
    simp [r, doubleGaussStationary, evalWithPowers]

def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase : CalculusRule :=
  doubleGaussPhase rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm firstExpOffset firstExpRate doubleFirstResidual "OnFirstLogPhase"

theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase_holds_complex :
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase.HoldsForAllExponents .complex :=
  double_gauss_on_phase rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm rfl true _

def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase : CalculusRule :=
  doubleGaussPhase rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm outerExpOffset outerExpRate doubleOuterResidual "OnExteriorLogPhase"

theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase_holds_complex :
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase.HoldsForAllExponents .complex :=
  double_gauss_on_phase rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm rfl false _

def rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue : CalculusRule :=
  doubleGaussStationary rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm

theorem rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue_holds_complex :
    rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue.HoldsForAllExponents .complex :=
  double_gauss_stationary rubi02_03Rule067TwoExpsTimesPowerOfLinearInExpClosedForm rfl rfl

def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase : CalculusRule :=
  doubleGaussPhase rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm firstExpOffset firstExpRate doubleFirstResidual "OnFirstLogPhase"

theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase_holds_complex :
    rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnFirstLogPhase.HoldsForAllExponents .complex :=
  double_gauss_on_phase rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm rfl true _

def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase : CalculusRule :=
  doubleGaussPhase rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm outerExpOffset outerExpRate doubleOuterResidual "OnExteriorLogPhase"

theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase_holds_complex :
    rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormOnExteriorLogPhase.HoldsForAllExponents .complex :=
  double_gauss_on_phase rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm rfl false _

def rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue : CalculusRule :=
  doubleGaussStationary rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm

theorem rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue_holds_complex :
    rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedFormAtStationaryValue.HoldsForAllExponents .complex :=
  double_gauss_stationary rubi02_03Rule068TwoExpsTimesPowerOfLinearInExpClosedForm rfl rfl

end OSR.Rubi

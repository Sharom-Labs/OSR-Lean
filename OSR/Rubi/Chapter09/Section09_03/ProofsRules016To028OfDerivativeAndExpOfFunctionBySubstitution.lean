module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter09.Section09_03.StatedRules001To067
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.ReadsDerivative
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 9.3: `F^v(x)` for an unknown function `v`, and a sum with an unknown factor -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (L : InterpretationLaws I P) (B : ExponentialBaseLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.conditions rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.body rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.result := by
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  rw [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm] at hc hF ⊢
  read_powers at hc hF ⊢
  have k := (rd.near (f := "v") (hF.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)).self_of_nhds
  have l0 := B.ln_ne _ (by tauto) (by tauto : env "F" ≠ 1)
  refine ⟨_, _, (((B.hasDerivAt_pow_comp L.fn k (hF.mono fun v hv => hv.2.2)).const_mul (env "q")).mul_const (I.ln (env "F"))⁻¹), ?_,
    hF.mono fun v hv => ⟨by tauto, rfl⟩⟩
  · field_simp

/-- Where the square root of `F ≠ 0` has a value, every power of `F` has one. -/
def Section09_03.PowersDefinedWhereSqrtDefined (I : FieldInterpretation 𝕜) (P : PowerExtension I) : Prop :=
  ∀ F : 𝕜, I.rootDefined F 2 → F ≠ 0 → ∀ p, P.powDefined F p

theorem Section09_03.powersDefinedWhereSqrtDefined_real (E : HeadInterpretation ℝ) : PowersDefinedWhereSqrtDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) := by
  intro F h h0 p
  refine .inl (lt_of_le_of_ne ?_ (Ne.symm h0))
  exact h.2

theorem Section09_03.powersDefinedWhereSqrtDefined_complex (E : HeadInterpretation ℂ) : PowersDefinedWhereSqrtDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) := by
  intro F h h0 p
  refine .inl ?_
  exact h.2.resolve_right h0

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (B : Section09_03.PowersDefinedWhereSqrtDefined I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.conditions rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.body rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.result rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.integrals rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.substs := by
  refine L.substitution_holds_near_point fun env hc t h => ?_
  rw [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution] at hc h ⊢
  read_powers at hc h ⊢
  have k := (rd.near (f := "v") (h.mono fun v hv => ⟨hv.2.1, hv.1.1.2⟩)).self_of_nhds
  have h0 := h.self_of_nhds
  have hB := B _ hc.2 (L.pow.ne_zero _ _ h0.2.2)
  refine ⟨fun v => I.ext.fn "v" [v], _, env "q", k, h.mono fun v hv => hv.2.1, fun _ => rfl,
    (L.eventually_powDefined continuousAt_id h0.1.2.2).mono fun w hw => ⟨hw, hB _⟩, by ring, .of_forall fun v Φ => ?_⟩
  read_powers

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (.realWithHeads E) (.real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE)⟩

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_of_laws (.complexWithHeads E) (.complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.withConstantsOffCut with id := "integration.rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut" }

/-- The heads of `rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut`. -/
noncomputable def rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads

theorem rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_03Rule027DerivativeTimesExpOfFunctionClosedFormWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm.heads] <;> decide) rubi09_03Rule027DerivativeTimesExpOfFunctionClosedForm_holds_off_all_cuts

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (.realWithHeads E) (Section09_03.powersDefinedWhereSqrtDefined_real E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_of_laws (.complexWithHeads E) (Section09_03.powersDefinedWhereSqrtDefined_complex E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.withConstantsOffCut with id := "integration.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut" }

/-- The heads of `rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut`. -/
noncomputable def rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads

theorem rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut_holds_complex : OSR.Rubi.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitutionWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution.heads] <;> decide) rubi09_03Rule028DerivativeTimesFunctionPowerTimesExpOfFunctionSubstitution_holds_off_all_cuts

/-- `a I1 + b q (∫ x^n dx)[x = y]`: the first integral stays an integral over `x`. -/
theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (L : InterpretationLaws I P) (rd : DerivativeHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P "x" rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.conditions rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.body rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.result rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.integrals rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.substs := by
  refine L.substitution_holds_in_second_integral (by decide) fun env hc t h => ?_
  rw [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution] at h ⊢
  read_powers at h ⊢
  have k := rd.near (f := "y") (h.mono fun v hv => ⟨hv.2.1, hv.1.2⟩)
  have h0 := h.self_of_nhds
  refine ⟨fun v => I.ext.fn "y" [v], _, env "a", env "b" * env "q", k.self_of_nhds, h.mono fun v hv => hv.2.1,
    fun _ => rfl, h.mono fun v hv => hv.1, L.eventually_powDefined continuousAt_id h0.2.2, by ring, .of_forall fun v z₁ z₂ => ?_⟩
  read_powers

theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (.realWithHeads E) (derivativeHeadHasItsMeaning_real (by simp [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads]) hE)⟩

theorem rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads, Heads.derivative], fun E hE =>
    rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution_holds_of_laws (.complexWithHeads E) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_03Rule016DerivativeTimesBinomialInFunctionSubstitution.heads]) hE)⟩

end

end OSR.Rubi

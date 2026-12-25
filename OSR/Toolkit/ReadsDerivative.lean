module

public import OSR.Heads.Comparison
public import OSR.Heads.Derivative

@[expose] public section
noncomputable section

/-! The predicates "agree" and "differentiable", and the derivative of an unknown function of `x`: what a rule with these heads means in an interpretation. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {L : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} {t : 𝕜}

/-- `I` reads `osr1#agree[f, g]` as: `f = g` wherever both are defined. -/
def AgreeHeadHasItsMeaning (I : FieldInterpretation 𝕜) : Prop :=
  ∀ f g, I.ext.pred ⟨"osr1", "agree"⟩ [f, g] [] ↔ ∀ v, f.dom v → g.dom v → f.val v = g.val v

/-- `I` reads `osr1#differentiable[u]`: `u` is differentiable where it is defined nearby. -/
def DifferentiableHeadHasItsMeaning (I : FieldInterpretation 𝕜) : Prop :=
  ∀ u, I.ext.pred ⟨"osr1", "differentiable"⟩ [u] [] ↔
    ∀ v, (∀ᶠ w in 𝓝 v, u.dom w) → DifferentiableAt 𝕜 u.val v

/-- `I` reads `calculus1#diff[u, t]` as the derivative of `u` at `t`. -/
structure DerivativeHeadHasItsMeaning (I : FieldInterpretation 𝕜) : Prop where
  val : ∀ f t, I.ext.bind ⟨"calculus1", "diff"⟩ [f] [t] = deriv f t
  dom : ∀ f t, I.ext.bindDefined ⟨"calculus1", "diff"⟩ [f] [t] ↔
    (∀ᶠ v in 𝓝 t, f.dom v) ∧ DifferentiableAt 𝕜 f.val t

theorem agreeHeadHasItsMeaning_real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSemantics.real l) : AgreeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem agreeHeadHasItsMeaning_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.agree ∈ l)
    (hE : E.Admits HeadSemantics.complex l) : AgreeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
  fun f g => hE _ hl _ rfl [f, g] []

theorem differentiableHeadHasItsMeaning_real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.differentiable ∈ l)
    (hE : E.Admits HeadSemantics.real l) : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) :=
  fun u => hE _ hl _ rfl [u] []

theorem differentiableHeadHasItsMeaning_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics}
    (hl : Heads.differentiable ∈ l) (hE : E.Admits HeadSemantics.complex l) :
    DifferentiableHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
  fun u => hE _ hl _ rfl [u] []

theorem derivativeHeadHasItsMeaning_real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSemantics.real l) : DerivativeHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

theorem derivativeHeadHasItsMeaning_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.derivative ∈ l)
    (hE : E.Admits HeadSemantics.complex l) : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨fun f t => (hE _ hl _ rfl).1 [f] [t], fun f t => (hE _ hl _ rfl).2 [f] [t]⟩

end

end OSR.Toolkit

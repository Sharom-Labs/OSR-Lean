module

public import OSR.Toolkit.ReadsDerivative

@[expose] public section

/-! A total function with no derivative at one point, for testing written residuals. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

noncomputable def pointJump (atZero elsewhere t : 𝕜) : 𝕜 := by
  classical
  exact if t = 0 then atZero else elsewhere

theorem pointJump_not_differentiable {a b : 𝕜} (hab : a ≠ b) :
    ¬ DifferentiableAt 𝕜 (pointJump a b) 0 := by
  intro h
  have H₁ : Tendsto (pointJump a b) (𝓝[≠] (0 : 𝕜)) (𝓝 a) := by
    simpa [pointJump] using h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
  have H₂ : Tendsto (pointJump a b) (𝓝[≠] (0 : 𝕜)) (𝓝 b) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [show ∀ᶠ v in 𝓝[≠] (0 : 𝕜), v ≠ 0 from self_mem_nhdsWithin] with v hv
    simp [pointJump, hv]
  exact hab (tendsto_nhds_unique H₁ H₂)

/-- Give `u` the point-jump interpretation and all other function variables value one. -/
noncomputable def withPointJump (E : HeadInterpretation 𝕜) (a b : 𝕜) : HeadInterpretation 𝕜 :=
  { E with
    fn := fun s xs => if s = "u" then pointJump a b (xs.headD 0) else 1
    fnDefined := fun _ _ => True }

theorem withPointJump_admits {E : HeadInterpretation 𝕜} {sel : HeadSemantics → Option (HeadMeaning 𝕜)}
    {hs : List HeadSemantics} (h : E.Admits sel hs) (a b : 𝕜) : (withPointJump E a b).Admits sel hs := by
  intro head hh m hm
  have hg := h head hh m hm
  cases m <;> exact hg

/-- The derivative binder cannot hide a missing derivative, regardless of its surrounding coefficient. -/
theorem pointJump_derivative_undefined {I : FieldInterpretation 𝕜} (rd : DerivativeHeadHasItsMeaning I)
    {a b : 𝕜} (hab : a ≠ b) (f : PartialFunction 𝕜) (hf : f.val = pointJump a b) :
    ¬ I.ext.bindDefined ⟨"calculus1", "diff"⟩ [f] [0] := by
  rw [rd.dom, hf]
  exact fun h => pointJump_not_differentiable hab h.2

end OSR.Toolkit

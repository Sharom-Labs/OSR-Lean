module

public import OSR.Calculus
import OSR.Toolkit.JumpNoAntiderivative

@[expose] public section
noncomputable section

/-! # Values and derivatives across the branch cut of the logarithm. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.CalculusAudit

section
open Filter Set Complex
open scoped Topology Real

/-- On the negative real axis, the limit from below has imaginary part −π
while the value of the principal logarithm has imaginary part π. -/
theorem not_continuousAt_log_of_neg_real {z : ℂ} (hre : z.re < 0) (him : z.im = 0) :
    ¬ ContinuousAt Complex.log z := by
  intro hc
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] z) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simpa only [Set.mem_ofPred_eq, him] using (le_refl (0 : ℝ)))
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    hre him
  have point : Tendsto Complex.log (𝓝[s] z) (𝓝 (Complex.log z)) :=
    hc.continuousWithinAt.tendsto
  have eq := congrArg Complex.im (tendsto_nhds_unique point below)
  simp [Complex.log_im, Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩] at eq
  linarith [Real.pi_pos]

/-- The published interpretation's guard holds throughout a neighbourhood of
the witness. The proposed derivative value is defined there and fails at -1. -/
theorem exists_ne_zero_not_hasDerivAt_log :
    ∃ t : ℂ, (∀ᶠ z in 𝓝 t, z ≠ 0) ∧ t ≠ 0 ∧ ¬ HasDerivAt Complex.log (1 / t) t := by
  refine ⟨-1, ?_, by simp, fun hd => not_continuousAt_log_of_neg_real (by simp) (by simp) hd.continuousAt⟩
  exact isOpen_ne.mem_nhds (by simp)

end

end OSR.CalculusAudit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem not_holds_complex_across_log_cut (r : CalculusRule) (hr : r.shape = .antiderivRec) (env : String → ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env r.x z) r.body)
    (bad : ∀ k : String → ℂ, ¬ ContinuousAt (fun z =>
      eval FieldInterpretation.complex (assignmentWithIntegralValues env (r.integrals.map Prod.fst) (fun h z => (z+1)*k h) r.x z) r.result) (-1)) :
    ¬ r.Holds .complex := by
  intro valid
  let k (h : String) := ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x (-1)))).getD 0
  let Φ (h : String) (z : ℂ) := (z+1)*k h
  have slopes : ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env r.x (-1)) i.2) (-1) := by
    intro i hi
    have hk : k i.1 = eval FieldInterpretation.complex (Function.update env r.x (-1)) i.2 := by simp [k,lookup i hi]
    have h := ((hasDerivAt_id' (-1:ℂ)).add_const 1).mul_const (k i.1)
    simpa only [one_mul,hk,Φ] using h
  simp only [CalculusRule.Holds,hr] at valid
  exact bad k (((valid env guards _ source).2 Φ slopes).2.continuousAt)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A continuous expression of `w` and `log w` that takes different values on
the two sides of the cut is discontinuous at `-1`. -/
theorem not_continuousAt_comp_log_of_jump (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I))) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w)) (-1) := by
  intro hc
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have hlim : Tendsto Complex.log (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-(Real.pi * Complex.I))) := by
    have h := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
      (by norm_num) (by norm_num)
    simpa [sub_eq_add_neg] using h
  have hid : Tendsto (fun w : ℂ => w) (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (-(Real.pi * Complex.I)))) := hΨ.tendsto.comp (hid.prodMk_nhds hlim)
  have h2 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (Real.pi * Complex.I))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z.im < 0}))
    simpa [Complex.log_neg_one] using this
  exact hne (tendsto_nhds_unique h2 h1)

/-- A recursive rule is refuted by a point near which the integrand is defined
and a choice of antiderivatives for which the result is not continuous there. -/
theorem not_reductionHolds_of_result_not_continuousAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {x : String} {cs : List Condition} {F G : Expr} {ints : List (String × Expr)}
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t)
    (hnc : ¬ ContinuousAt (fun v => eval I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) t) :
    ¬ ReductionHolds I x cs F G ints :=
  fun h => hnc (((h env hc t hF).2 Φ hΦ).2.continuousAt)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- The discontinuity survives the addition of a continuous function. -/
theorem not_continuousAt_comp_log_add_of_jump (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I)))
    (g : ℂ → ℂ) (hg : ContinuousAt g (-1)) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w) + g w) (-1) := by
  intro h
  apply not_continuousAt_comp_log_of_jump Ψ hΨ hne
  convert h.sub hg using 1
  funext w
  simp

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem equal_values_across_log_cut (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.continuousAt.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

end

open Filter Topology in
/-- A nonvanishing continuous weight cannot remove the jump of `log(-z)` at `z = 1`. -/
theorem no_antiderivative_across_negative_log {f W : ℂ → ℂ} {a : ℂ}
    (hW : ContinuousAt W 1) (h0 : W 1 ≠ 0)
    (he : f =ᶠ[𝓝 1] fun z => W z * (a + Complex.log (-z))) :
    ¬ ∃ F : ℂ → ℂ, ∀ᶠ z in 𝓝 1, HasDerivAt F (f z) z := by
  apply OSR.Toolkit.no_antiderivative_of_not_continuousAt
  intro hf
  have h : ContinuousAt (fun z : ℂ => W z * (a + Complex.log (-z))) 1 := hf.congr he
  have hlog : ContinuousAt (fun z : ℂ => Complex.log (-z)) 1 := by
    refine ((h.div hW h0).sub (continuousAt_const (y := a))).congr ?_
    filter_upwards [hW.eventually_ne h0] with z hz
    change W z * (a + Complex.log (-z)) / W z - a = Complex.log (-z)
    rw [mul_div_cancel_left₀ _ hz, add_sub_cancel_left]
  have hneg : ContinuousAt (fun z : ℂ => -z) (-1) := by fun_prop
  have hc := hlog.comp_of_eq hneg (show -(-1 : ℂ) = 1 by simp)
  exact CalculusAudit.not_continuousAt_log_of_neg_real (z := -1) (by norm_num) (by norm_num)
    (by simpa [Function.comp_def] using hc)

end OSR.Toolkit

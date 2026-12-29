module

public import OSR.Heads.EllipticE
import OSR.Toolkit.BranchCuts

@[expose] public section
noncomputable section

/-! # Real elliptic primitives on their written domains

The defining integral follows the path from zero to the given amplitude.
Positivity of the endpoint radicand alone is not sufficient for that path:
an intermediate radicand can vanish or become negative.

A nonzero real affine slope supplies a neighborhood of amplitude zero for
any real parameter. On this neighborhood both real heads have values.
For a primitive involving a scaled radicand, the same path condition then
supplies the square-root identity without restricting the parameter globally.

The real cut expression `1 + 0 * result` records exactly where the written
result is defined: its value is positive whenever it has a value. The rule
uses neighborhoods of that set, as required for the derivative.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

/-- An antiderivative on the exact domain of the written result. The caller proves
that the source and the result are simultaneously defined on a neighborhood. -/
theorem antiderivative_on_written_domain {r : CalculusRule} {hs : List HeadSemantics}
    (hr : r.shape = .antideriv ∧ r.excluded = [] ∧ r.offCutReal = [.app2 .add (.int 1) (.app2 .mul (.int 0) r.result)])
    (hsup : AllHeadsHaveMeaning HeadSemantics.real hs)
    (h : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∃ s, ∀ᶠ v in 𝓝 s, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.body ∧ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) (Function.update env r.x v) r.result)
    (hd : ∀ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real hs → ∀ env : String → ℝ,
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env c) →
      ∀ t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x t) r.result →
      HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env r.x v) r.result) (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) (Function.update env r.x t) r.body) t) :
    r.HoldsOffAllCutsWithHeads hs .real := by
  obtain ⟨hshape, hex, hcut⟩ := hr
  refine ⟨hsup, fun E hE => ?_⟩
  rw [hcut]
  refine ⟨fun env hc _ => ?_, ?_⟩
  · obtain ⟨s, h⟩ := h E hE env hc
    refine ⟨s, h.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.1, ?_⟩⟩
    simpa [DefinedWithPowers, evalWithPowers] using hv.2
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers,
    CalculusRule.awayFromBranchCuts, hex, hshape]
  intro env hc t ht
  have hh := ht.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv).2
  have hh' := hh.mono fun v hv => by simpa [DefinedWithPowers, evalWithPowers] using hv
  exact ⟨hh', by rw [evalWithPowers_undefinedOnBranchCutsOf]; exact hd E hE env hc t hh'.self_of_nhds⟩

/-- Every real elliptic parameter admits amplitudes near zero, which a
nonconstant affine phase reaches. -/
theorem elliptic_path_near_zero (e f m : ℝ) (hf : f ≠ 0) :
    ∃ s, ∀ᶠ v in 𝓝 s, RealEllipticDomain (e + f * v) m := by
  let s := -e / f
  have hs : e + f * s = 0 := by dsimp [s]; field_simp; ring
  have hφ : ContinuousAt (fun v : ℝ => e + f * v) s := by fun_prop
  have hr : ContinuousAt (fun v : ℝ => 1 - m * Real.sin (e + f * v) ^ 2) s := by fun_prop
  refine ⟨s, ?_⟩
  filter_upwards [hφ.eventually (Ioo_mem_nhds (show -(Real.pi / 2) < e + f * s by rw [hs]; linarith [Real.pi_pos])
    (show e + f * s < Real.pi / 2 by rw [hs]; linarith [Real.pi_pos])), hr.eventually (lt_mem_nhds (a := 0) (by simp [hs]))] with v hv hw
  exact realEllipticDomain_of_abs_le hv.1.le hv.2.le hw

/-- A real radicand scaled by a positive endpoint: the path gives both
source definedness and the square-root identity needed by the primitive. -/
theorem real_sqrt_of_elliptic_radicand {k r φ m : ℝ} (hk : 0 < k) (hn : 0 ≤ 1 - m * Real.sin φ ^ 2)
    (hr : r = k * (1 - m * Real.sin φ ^ 2)) : 0 ≤ r ∧ √r = √k * √(1 - m * Real.sin φ ^ 2) := by
  rw [hr, Real.sqrt_mul hk.le]
  exact ⟨mul_nonneg hk.le hn, rfl⟩

/-- The first-kind derivative transports through the affine phase and its
written root prefactor on the full real elliptic domain. -/
theorem hasDerivAt_realEllipticF_scaled_affine {c d k m t r : ℝ} (hd : d ≠ 0) (hk : 0 < k)
    (hp : RealEllipticDomain (c + d * t) m) (hr : r = k * (1 - m * Real.sin (c + d * t) ^ 2)) :
    HasDerivAt (fun x => (d * √k)⁻¹ * realEllipticF (c + d * x) m) (√r)⁻¹ t := by
  have h := (hasDerivAt_realEllipticF hp).comp t (((hasDerivAt_id' t).const_mul d).const_add c)
  refine (h.const_mul _).congr_deriv ?_
  rw [(real_sqrt_of_elliptic_radicand hk hp.pos.le hr).2]
  simp only [mul_inv_rev, mul_one]
  field_simp

/-- The second-kind derivative with the same affine phase and real radicand
transport, including the zeros allowed by the second-kind head. -/
theorem hasDerivAt_realEllipticE_scaled_affine {c d k m t r : ℝ} (hd : d ≠ 0) (hk : 0 < k)
    (hp : RealEllipticEDomain (c + d * t) m) (hr : r = k * (1 - m * Real.sin (c + d * t) ^ 2)) :
    HasDerivAt (fun x => (√k * d⁻¹) * realEllipticE (c + d * x) m) √r t := by
  have h := (hasDerivAt_realEllipticE (c + d * t) m).comp t (((hasDerivAt_id' t).const_mul d).const_add c)
  refine (h.const_mul _).congr_deriv ?_
  rw [(real_sqrt_of_elliptic_radicand hk hp.radicand_nonneg hr).2]
  field_simp

end OSR.Toolkit

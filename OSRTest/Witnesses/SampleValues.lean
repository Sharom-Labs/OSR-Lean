module

public import OSR.Toolkit.WeightedRecurrence
import OSR.SymbolicDerivative.IntervalBounds

@[expose] public section
noncomputable section

/-! Sample values of the coefficients, and bounds at the sample points, that several files of checks use. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Environment slots v and Fx can vary with the argument along with the
weight u. A locally constant coefficient suffices for the transformed primitive. -/
theorem hasDerivAt_const_mul_of_weightedRecurrenceStep_varying_parameters {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K}
    {cs : List Condition} {F H C : Expr} (cert : WeightedRecurrenceStep I cs F H C)
    (ρ : K → String → K) (U : K → K) (t L : K)
    (gs : ∀ᶠ z in 𝓝 t, ∀ c ∈ cs, c.Holds I (ρ z))
    (src : ∀ᶠ z in 𝓝 t, Defined I (assignmentWithUAndX (ρ z) z (U z)) F)
    (coeff : ∀ᶠ z in 𝓝 t, eval I (ρ z) C=L) :
    (∀ᶠ z in 𝓝 t, Defined I (ρ z) C ∧ Defined I (assignmentWithUAndX (ρ z) z (U z)) H) ∧
    ∀ Φ : K → K, HasDerivAt Φ (eval I (assignmentWithUAndX (ρ t) t (U t)) H) t →
      HasDerivAt (fun z=>eval I (ρ z) C*Φ z) (eval I (assignmentWithUAndX (ρ t) t (U t)) F) t := by
  refine ⟨?_,?_⟩
  · filter_upwards [gs,src] with z g s
    exact ⟨(cert _ g _ _ s).1,(cert _ g _ _ s).2.1⟩
  · intro Φ deriv
    rw [(cert _ gs.self_of_nhds _ _ src.self_of_nhds).2.2,coeff.self_of_nhds]
    exact (deriv.const_mul L).congr_of_eventuallyEq (coeff.mono (fun z h=> congrArg (fun y=> y * Φ z) h))

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

def sampleWithCEqTwoAndAEqUEqOne {K : Type} [OfNat K 2] [One K] [Zero K] (s : String) : K :=
  if s="c" then 2 else if s="a" ∨ s="u" then 1 else 0

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def sampleOnesWithGivenPhase {R : Type} [Field R] (phase : R) (k : String) : R :=
  if k = "n2" then 2 else if k = "d" then phase else 1

end

section
open OSR OSR.Calculus Filter Topology

theorem eventually_pos_and_abs_inv_two_mul_lt_one : ∀ᶠ w:ℝ in 𝓝 1, 0<w ∧ w≠0 ∧ 0<2*w ∧
    -1 < (2*w)⁻¹ ∧ (2*w)⁻¹ < 1 := by
  filter_upwards [eventually_gt_nhds (by norm_num : (3/4:ℝ)<1)] with w hw
  have pos : 0<w := by linarith
  have hp : 1<2*w := by linarith
  have hq : 0<(2*w)⁻¹ := by positivity
  exact ⟨pos,pos.ne',by linarith,by linarith,inv_lt_one_of_one_lt₀ hp⟩

theorem inv_between_neg_one_and_one_of_one_lt {u:ℝ} (h:1<u) : u≠0 ∧ -1<u⁻¹ ∧ u⁻¹<1 := by
  have pos : 0 < u := by linarith
  exact ⟨pos.ne',by have := inv_pos.mpr pos; linarith,inv_lt_one_of_one_lt₀ h⟩

end

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

def _root_.OSR.Rubi.rubi05_01_01Rule005PowerOfLinearInArcsinSubstitutionNondegenerate.sharedSampleAssignment (sgn : ℤ) (key : String) : ℝ :=
  if key="e" then sgn else if key="e2" then -1 else 1

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]
open Filter Topology

/-- Wildcards may vary with x. The guard and the source domain are checked
pointwise in the same environment. -/
def WeightedReductionHoldsWithVaryingParameters (r : CalculusRule) : Prop :=
  ∀ (ρ : ℝ → String → ℝ) (U : ℝ → ℝ) (t : ℝ),
    (∀ᶠ z in 𝓝 t, ∀ c ∈ r.conditions, c.Holds FieldInterpretation.real (ρ z)) →
    (∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (assignmentWithUAndX (ρ z) z (U z)) r.body) →
    (∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (assignmentWithUAndX (ρ z) z (U z)) r.integrals[0]!.2) ∧
    ∀ Φ : ℝ → ℝ, HasDerivAt Φ (eval FieldInterpretation.real (assignmentWithUAndX (ρ t) t (U t)) r.integrals[0]!.2) t →
      HasDerivAt Φ (eval FieldInterpretation.real (assignmentWithUAndX (ρ t) t (U t)) r.body) t

theorem weightedReductionHoldsWithVaryingParameters_of_weightedRecurrenceStep (r : CalculusRule)
    (step : WeightedRecurrenceStep FieldInterpretation.real r.conditions r.body r.integrals[0]!.2 (.int 1)) :
    WeightedReductionHoldsWithVaryingParameters r := by
  intro ρ U t gs src
  have result := hasDerivAt_const_mul_of_weightedRecurrenceStep_varying_parameters step ρ U t 1 gs src (Eventually.of_forall (fun _ => by simp [eval]))
  simpa [Defined,eval] using result

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi04_01_12Rule033XPowerTimesSinOfBinomialSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues : String → ℝ
  | "m" => 0
  | "n" => 2
  | _ => 1

noncomputable def _root_.OSR.Rubi.rubi04_01_02_02Rule001CosTimesTwoPowersOfLinearInSinSubstitutionNondegenerate.sampleAssignmentInWitnessesSampleValues : String → ℝ
  | _ => 1

noncomputable def _root_.OSR.Rubi.rubi04_07_09Rule049PowerOfSinOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

def _root_.OSR.Rubi.rubi07_01_02Rule005XPowerTimesPowerOfLinearInArcsinhReductionNondegenerate.sharedSampleAssignment (m n : ℤ) : String → ℝ
  | "m" => m | "n" => n | _ => 1

end

end OSR.Toolkit

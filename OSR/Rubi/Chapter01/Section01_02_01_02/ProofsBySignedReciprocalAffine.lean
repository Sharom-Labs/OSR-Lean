module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule063AndVersion4_16Rules099To100
public import OSR.Toolkit.BalancedAffineReciprocal
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
-- The coverage source row also exports the existing refutations.
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsOfWrittenNegativeDiscriminants -- shake: keep
import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsReciprocalAffineQuadraticComplex -- shake: keep

@[expose] public section
noncomputable section

/-! # Balanced affine–quadratic powers at real integer and noninteger orders

The reciprocal affine coordinate makes the quadratic weight homogeneous.
The scaling factor is positive even if the original quadratic is negative;
in that case a defined source has integral quadratic order and the same
identity follows by integer powers.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.BalancedAffineReciprocal
open OSR.FractionalPower.RealCounterexample Filter Topology

namespace SignedReciprocalAffine

abbrev movingConditions : List Condition := [balance, .ne (v "e") (z 0)]

private def witness (s : String) : ℝ :=
  if s = "m" then -1/2 else if s = "p" then -3/4 else 1

private theorem near_zero : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1+t ∧ 0 < 1+t+t^2 :=
  ((show ContinuousAt (fun t : ℝ => 1+t) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
  ((show ContinuousAt (fun t : ℝ => 1+t+t^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

end SignedReciprocalAffine

open SignedReciprocalAffine

/-- Take the reciprocal of the moving affine factor. No discriminant root,
Gauss head, or sign restriction on a defined quadratic power is required. -/
def rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine : CalculusRule :=
  { rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.id ++ "ByReciprocalAffine"
    shape := .antiderivSubst
    conditions := movingConditions
    result := mul factor (v "I1")
    integrals := [("I1", power (radicand true) (v "p"))]
    substs := [("I1", coordinate)]
    offCutReal := [], offCutComplex := [], excluded := [] }

theorem rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine_holds_real : rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine.HoldsForAllExponents .real :=
  movingRule_holds_real_of_conditions rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm true rfl rfl (fun _ hc =>
    ⟨by simpa [exprValue] using hc.1.2.2, by simpa [exprValue] using hc.2.1.2.2⟩)

/-- The original selectors already give the balance and nonzero moving slope. -/
theorem rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.heads [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.heads
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm.heads, Heads.hypergeometric2F1])
  refine ⟨by simp, ?_, ⟨E, witness, 0, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · real_defined [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm, witness, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads]
  · filter_upwards [near_zero] with x ⟨hL, hQ⟩
    real_defined [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm, witness, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, Function.update, hL, hL.ne', hQ, hQ.ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine, by simp, ?_, ht.2⟩
    intro cond hc
    simp only [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine, movingConditions, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ht.1 balance (by simp [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm, balance])
    · apply ht.1
      simp [rubi01_02_01_02Rule063LinearPowerTimesQuadraticPowerClosedForm, v, z]

end OSR.Rubi

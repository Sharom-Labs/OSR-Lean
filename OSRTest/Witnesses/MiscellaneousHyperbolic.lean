module

public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReduction
public import OSR.Rubi.Chapter06.Section06_07_06.ProofsRules006To009OfLinearPowerByReduction
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRule015XPowerTimesSinhOfLinearInLogOfXPowerClosedForm
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRule016XPowerTimesCoshOfLinearInLogOfXPowerClosedForm
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReduction
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules003To014WithPowersOfCoshOrSinhOfLinearInLogOfX
public import OSR.Rubi.Chapter06.Section06_07_08.ProofsRules018To028WithPowersOfCoshOrSinhOfLinearInLogOfX
public import OSR.Rubi.Chapter06.Section06_07_09.ProofsRules051To075ByRewriting
public import OSRTest.Witnesses.Applies

@[expose] public section
noncomputable section

/-! Checks of rules (miscellaneous hyperbolic): sample points where a rule applies, conditions that cannot be dropped, and refuted or superseded variants. The rule proofs do not import this module. -/

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- Includes a zero of the affine factor at the evaluation point (m=1). -/
def _root_.OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic (high : Bool) (s : String) : ℝ :=
  if s = (if high then "e" else "c") then 0 else 1


end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem _root_.OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

theorem _root_.OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_integrand_undefined_at_sample_pole : ¬ Defined FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) "x" (-1)) Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem _root_.OSR.Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

theorem _root_.OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_integrand_undefined_at_sample_pole : ¬ Defined FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic false) "x" (-1)) Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem _root_.OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

theorem _root_.OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_integrand_undefined_at_sample_pole : ¬ Defined FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) "x" (-1)) Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "checkSample" "(" t:tactic ")" : tactic => `(tactic| ($t <;> positivity))

theorem _root_.OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

theorem _root_.OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_applies_somewhere_real : RealRuleAppliesAt Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) 0 := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  constructor
  · checkSample (norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2])
  · have pos : ∀ᶠ v in 𝓝 (0:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+0))
    filter_upwards [pos] with v hv
    have h := (Real.sinh_pos_iff.mpr hv).ne'
    checkSample (norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2,h])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_integrand_undefined_at_sample_pole : ¬ Defined FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic true) "x" (-1)) Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body := by
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, i1, i2]

/-- A negative exponent tests the source's nonzero-base obligation. -/
def _root_.OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment (high : Bool) (s : String) : ℝ :=
  if s="n" then -2 else Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic high s

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "finishPos" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> first | positivity | (repeat' apply And.intro <;> positivity)))

theorem _root_.OSR.Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) "x" 1) Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) "x" 1) Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule007LinearPowerTimesCschPowerTimesCothReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) "x" 1) Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule008LinearPowerTimesSechSquaredTimesTanhPowerReductionListCopyNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment false) "x" 1) Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule009LinearPowerTimesCschSquaredTimesCothPowerReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) "x" 1) Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule021LinearPowerTimesSechSquaredTimesPowerOfLinearInTanhReductionListCopyNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) "x" 1) Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule022LinearPowerTimesCschSquaredTimesPowerOfLinearInCothReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) "x" 1) Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule023LinearPowerTimesSechTimesTanhTimesPowerOfLinearInSechReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

theorem _root_.OSR.Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate_applies_somewhere_real_negative_sample :
    RealRuleAppliesAt Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) 1 ∧
    0 < eval FieldInterpretation.real (Function.update (Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment true) "x" 1) Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate.body := by
  have im2 : intValue? (-2:ℝ) = some (-2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some 1 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have p2 : 0 < Real.sinh (2:ℝ) := Real.sinh_pos_iff.mpr (by norm_num)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · finishPos (norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2])
  · have hpos : ∀ᶠ v in 𝓝 (1:ℝ), 0 < 1+v :=
      ((continuous_const.add continuous_id).continuousAt).eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1+1))
    filter_upwards [hpos] with v hv
    have hs := Real.sinh_pos_iff.mpr hv
    have hc := Real.cosh_pos (1+v)
    finishPos (norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, Defined, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, hs.ne', hc.ne'])
  · finishPos (norm_num [Rubi.rubi06_07_06Rule024LinearPowerTimesCschTimesCothTimesPowerOfLinearInCschReductionNondegenerate, eval, FieldInterpretation.real, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignment, Rubi.rubi06_07_06Rule006LinearPowerTimesSechPowerTimesTanhReductionNondegenerate.sharedSampleAssignmentInWitnessesMiscellaneousHyperbolic, im2, i1, i2, RealFunctions.sech, RealFunctions.csch, RealFunctions.coth, Real.tanh_eq_sinh_div_cosh])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem _root_.OSR.Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_applies_somewhere_real : RuleAppliesSomewhere FieldInterpretation.real Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy_applies_somewhere_complex : RuleAppliesSomewhere FieldInterpretation.complex Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, iN1, i0, i1, i2, hw, hu]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem _root_.OSR.Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_applies_somewhere_real : RuleAppliesSomewhere FieldInterpretation.real Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy_applies_somewhere_complex : RuleAppliesSomewhere FieldInterpretation.complex Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy := by
  let env : String → ℂ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" ∨ s = "m" then (1) else 0
  have iN1 : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℂ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℂ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, iN1, i0, i1, i2]
  · have hn : ∀ᶠ w in 𝓝 (1:ℂ), w ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
    have hn1 : ∀ᶠ w in 𝓝 (1:ℂ), 1+w ≠ 0 := (continuous_const.add continuous_id).continuousAt.eventually_ne (by norm_num : (1:ℂ)+1 ≠ 0)
    filter_upwards [hn, hn1] with w hw hu
    norm_num [Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCopy, Condition.Holds, Defined, eval, FieldInterpretation.complex, env, iN1, i0, i1, i2, hw, hu]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
local macro "closeWitness" : tactic =>
  `(tactic| first | assumption | positivity | (repeat' apply And.intro <;> positivity) | norm_num)
local macro "verifyWitness" "(" t:tactic ")" : tactic =>
  `(tactic| ($t <;> closeWitness))

theorem _root_.OSR.Rubi.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate_applies_somewhere_real : RuleAppliesSomewhere FieldInterpretation.real Rubi.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.rubi06_07_08Rule017XPowerTimesPowerOfSinhOfLinearInLogOfXPowerReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

theorem _root_.OSR.Rubi.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate_applies_somewhere_real : RuleAppliesSomewhere FieldInterpretation.real Rubi.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate := by
  let env : String → ℝ := fun s => if s = "a" ∨ s = "b" ∨ s = "d" ∨ s = "e" ∨ s = "c" ∨ s = "n" then (1) else if s = "p" then (2) else 0
  have iN1 : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  refine ⟨env, ?_, 1, ?_⟩
  · norm_num [Rubi.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2]
  · have hcne (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
    filter_upwards [Ioi_mem_nhds (show (0:ℝ)<1 by norm_num)] with w hw
    change 0 < w at hw
    have hp : 0 < 1+w := by linarith
    verifyWitness (norm_num [Rubi.rubi06_07_08Rule018XPowerTimesPowerOfCoshOfLinearInLogOfXPowerReductionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, env, iN1, i0, i1, i2, hw.ne', hp.ne', hcne])

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem _root_.OSR.Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_real_integer_exponents : Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate.Holds .real := by
  intro env hc
  exact Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem _root_.OSR.Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate_holds_real_integer_exponents : Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerateCorrectedTemplate.Holds .real := by
  intro env hc
  exact Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem _root_.OSR.Rubi.rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_real_integer_exponents : Rubi.rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionBranchSafe.Holds .real := by
  intro env hc
  exact Rubi.rubi06_07_08Rule015XPowerTimesSinhOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

theorem _root_.OSR.Rubi.rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe_holds_real_integer_exponents : Rubi.rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionBranchSafe.Holds .real := by
  intro env hc
  exact Rubi.rubi06_07_08Rule016XPowerTimesCoshOfLinearInLogOfXPowerClosedFormNondegenerate_holds_real_integer_exponents env (fun g hg => hc g (List.mem_cons_of_mem _ hg))

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate,Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi06_07_09Rule051PowerOfSinhOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

noncomputable def _root_.OSR.Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment : String → ℝ
  | "a" => 0
  | _ => 1

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)
local syntax "sampleDomain" simpArgs : tactic
macro_rules
| `(tactic| sampleDomain [$xs,*]) => `(tactic| norm_num [$xs,*] <;> (repeat' apply And.intro) <;> first | assumption | positivity | skip)

theorem _root_.OSR.Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate_applies_somewhere_real : RuleAppliesAtInItsVariable FieldInterpretation.real Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate _root_.OSR.Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment 0 := by
  have in1 : intValue? (-1:ℝ) = some (-1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i0 : intValue? (0:ℝ) = some (0:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1:ℝ) = some (1:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2:ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · intro g hg
    rnorm [Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate,Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds,Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]
  · have hz : ∀ᶠ w in 𝓝 (0:ℝ), 1+w ≠ 0 :=
      (continuousAt_const.add continuousAt_id).eventually_ne (by norm_num)
    sampleDomain [Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate, _root_.OSR.Rubi.rubi06_07_09Rule052PowerOfCoshOfQuotientOfLinearByLinearSubstitutionNondegenerate.sampleAssignment, Defined, eval, FieldInterpretation.real, in1,i0,i1,i2, RealFunctions.sec, RealFunctions.csc]

end

end OSR.Toolkit

module

public import OSR.Calculus
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
import OSR.FractionalPower.Semantics
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.Sine

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.6: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting_holds_real_integer_exponents : rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi04_01_06Rule050OneOverLinearInSecAndTanRewriting, Defined, eval, FieldInterpretation.real, i1, i2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact Toolkit.cancel_reciprocal_denominator _ _ _ _ _ hw.1 hw.2

theorem rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting_holds_real_integer_exponents : rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have i1 : intValue? (-1 : ℝ) = some (-1 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some (2 : ℤ) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  normalise [rubi04_01_06Rule051OneOverLinearInCscAndCotRewriting, Defined, eval, FieldInterpretation.real, i1, i2, RealFunctions.sec, RealFunctions.csc, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  exact Toolkit.cancel_reciprocal_denominator _ _ _ _ _ hw.1 hw.2

theorem rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting_holds_real_integer_exponents : rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.Holds .real := by
  apply Toolkit.holds_of_pointwise_integrand FieldInterpretation.real
  intro env guards w hw
  have g := guards _ (show rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.conditions[0]! ∈ rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting.conditions by simp [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting])
  normalise [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting,Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨n, hn⟩ := g
  normalise [rubi04_01_06Rule052CosPowerTimesPowerOfLinearInSecAndTanRewriting,Defined,eval,FieldInterpretation.real, hn, RealFunctions.csc, RealFunctions.sec, Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin] at hw ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let u := Real.cos (env "d" + env "e" * w)
  let v := Real.sin (env "d" + env "e" * w)
  have hu : u ≠ 0 := hw.2.1
  have factor : b + a*u + c*v = u*(a + b*u⁻¹ + c*(v/u)) := by field_simp; ring
  change (n < 0 → b+a*u+c*v ≠ 0) ∧ u^n*(a+b*u⁻¹+c*(v/u))^n = (b+a*u+c*v)^n
  rw [factor, mul_zpow]
  exact ⟨fun h => mul_ne_zero hu (hw.2.2 h), rfl⟩

end

end OSR.Rubi

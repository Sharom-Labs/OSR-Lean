module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_01_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_01_02.RuleLemmas
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression _root_.OSR.Rubi.rubi01_02_01_02Rule001LinearPowerTimesQuadraticPowerRewriting

/-- Release 1.2.1.2 #79: at `e = -1`, `m = 1/2`, `a = 1`, `b = c = 0` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting_not_holds_real : ¬rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env]
    norm_num [Real.rpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.body := by
    simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨Section01_02.eventually_neg_near_neg_one.mono fun x hx => Or.inl hx, Eventually.of_forall fun x => Or.inl
      ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, Toolkit.intValue_two_of_field⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env] at hI
  exact hI.1.elim (by norm_num) (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting_not_holds_complex : ¬rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "e" then -1 else if s = "a" then 1 else if s = "m" then
    1/2 else 0
  have hcs : ∀ c ∈ rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c :=
    by
    simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env]
    refine ⟨Or.inl ⟨2, Toolkit.intValue_two_of_field⟩, ?_⟩
    norm_num [Complex.cpow_neg_one]
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting.body := by
    simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨Section01_02.eventually_neg_mem_slitPlane_near_neg_one.mono fun x hx => Or.inl hx, ⟨Eventually.of_forall fun x => Or.inl
      ⟨2, Toolkit.intValue_two_of_field, by norm_num⟩, Toolkit.intValue_two_of_field⟩,
      Or.inl ⟨-1, (intValue?_eq_some_iff _ _).2 (by norm_num), fun _ => by simp [ComplexFunctions.sqrt]⟩⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_02_01_02Rule079XPowerOverSqrtQuadraticRewriting, env] at hI
  exact hI.1.elim Section01.neg_one_not_mem_slitPlane (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

end

section

open OSR OSR.Calculus Filter Topology

variable {K : Type} [NontriviallyNormedField K]

open Lean.Parser.Tactic

local syntax "projectNum" simpArgs (location)? : tactic
macro_rules
  | `(tactic| projectNum [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase_holds_real_integer_exponents : rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase.Holds .real :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase.conditions (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase])

theorem rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase_holds_complex_integer_exponents : rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase.Holds .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionExponentOneCase_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase.conditions (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionExponentOneCase])

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_real_integer_exponents : rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.Holds .real :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_of_laws_integer_exponents DerivativeLaws.real rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.conditions (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient]) (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient])

theorem rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_complex_integer_exponents : rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.Holds .complex :=
  rubi01_02_01_02Version4_16Rule013LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient_holds_of_laws_integer_exponents DerivativeLaws.complex rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient.conditions (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient]) (by simp [rubi01_02_01_02Rule068LinearTimesQuadraticPowerReductionWithoutLeadingCoefficient])

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.2 c76: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting_holds_real : rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.conditions
    rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.body rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.result
      rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_02Rule076LinearPowerOverSqrtQuadraticRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  have hc : c < 0 := hcs.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => Section01_02_01_02.quadratic_factors_pos_and_eq_mul hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

end

end OSR.Rubi

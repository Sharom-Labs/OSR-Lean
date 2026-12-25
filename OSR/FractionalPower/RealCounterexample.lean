module

public import OSR.FractionalPower.Semantics
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.Toolkit

@[expose] public section

/-! # Refuting rules over `ℝ` by a point where the result is undefined

A rule that lacks a condition such as `f ≠ 0` fails at `f = 0` when its integrand is still defined
near some point while its result divides by zero. The lemmas here reduce the refutation to that:
if the rule held, then the result would be defined at `x = 1`. The tactic `real_defined [r]`
unfolds the rule `r` and decides definedness at small numeric parameters. -/

namespace OSR.FractionalPower.RealCounterexample

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A property on `(1/2, 2)` holds near `1`. -/
theorem eventually_near_one_of_half_lt_lt_two {p : ℝ → Prop} (h : ∀ v, 1 / 2 < v → v < 2 → p v) :
    ∀ᶠ v in 𝓝 (1 : ℝ), p v :=
  Filter.mem_of_superset (Ioo_mem_nhds (by norm_num) (by norm_num)) fun v hv => h v hv.1 hv.2

/-- If a rule holds, its result is defined at `1` when its integrand is defined near `1`. -/
theorem exists_result_defined_at_one {I : FieldInterpretation ℝ} {P : PowerExtension I} (r : CalculusRule)
    (h : ReductionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals)
    (hn : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedWithPowers I P (Function.update env r.x v) r.body) :
    ∃ Φ, DefinedWithPowers I P (assignmentWithIntegralValues env (r.integrals.map (·.1)) Φ r.x 1) r.result := by
  refine ⟨fun s v => evalWithPowers I P (Function.update env r.x 1)
    ((r.integrals.lookup s).getD r.body) * v, ?_⟩
  refine ((h env hcs 1 (eventually_near_one_of_half_lt_lt_two hF)).2 _ fun i hi => ?_).1.self_of_nhds
  simpa [hn i hi] using (hasDerivAt_id' 1).const_mul
    (evalWithPowers I P (Function.update env r.x 1) i.2)

/-- `exists_result_defined_at_one` for a rule with substitutions. -/
theorem exists_substitution_result_defined_at_one {I : FieldInterpretation ℝ} {P : PowerExtension I} (r : CalculusRule)
    (h : SubstitutionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals r.substs)
    (hn : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedWithPowers I P (Function.update env r.x v) r.body) :
    ∃ Φ, DefinedWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env (r.integrals.map (·.1)) r.substs Φ r.x 1)
      r.result := by
  refine ⟨fun s v => evalWithPowers I P (Function.update env r.x (substitutedValueAtWithPowers I P env r.substs r.x s 1))
    ((r.integrals.lookup s).getD r.body) * v, ?_⟩
  refine ((h env hcs 1 (eventually_near_one_of_half_lt_lt_two hF)).2 _ fun i hi => ?_).1.self_of_nhds
  simpa [hn i hi] using (hasDerivAt_id' _).const_mul
    (evalWithPowers I P (Function.update env r.x (substitutedValueAtWithPowers I P env r.substs r.x i.1 1)) i.2)

/-- `exists_result_defined_at_one` for a rule with a closed result. -/
theorem closed_result_defined_at_one {I : FieldInterpretation ℝ} {P : PowerExtension I} (r : CalculusRule)
    (h : AntiderivativeHoldsForAllExponents I P r.x r.conditions r.body r.result) (env : String → ℝ)
    (hcs : ∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c)
    (hF : ∀ v, 1 / 2 < v → v < 2 →
      DefinedWithPowers I P (Function.update env r.x v) r.body) :
    DefinedWithPowers I P (Function.update env r.x 1) r.result :=
  (h env hcs 1 (eventually_near_one_of_half_lt_lt_two hF)).1.self_of_nhds

theorem add_pos_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := add_pos hx hy

theorem add_ne_zero_of_pos_real {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : x + y ≠ 0 := (add_pos hx hy).ne'

theorem nonneg_of_pos {x : ℝ} (h : 0 < x) : 0 ≤ x := h.le

theorem real_pow_zero (u : ℝ) : PowerExtension.real.pow u 0 = 1 := Real.rpow_zero u

theorem real_pow_two_and_pow_neg_one_and_pow_one (u : ℝ) : PowerExtension.real.pow u 2 = u ^ 2 ∧
    PowerExtension.real.pow u (-1) = u⁻¹ ∧ PowerExtension.real.pow u 1 = u :=
  ⟨PowerDerivativeLaws.real.pow_two u, PowerDerivativeLaws.real.pow_neg_one u, Real.rpow_one u⟩

theorem real_one_pow (p : ℝ) : PowerExtension.real.pow 1 p = 1 := Real.one_rpow p

theorem real_lt (a b : ℝ) : FieldInterpretation.real.lt a b ↔ a < b := Iff.rfl

theorem real_powDefined_iff (u p : ℝ) :
    PowerExtension.real.powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := Iff.rfl

theorem real_pow_pos {u : ℝ} (p : ℝ) (h : 0 < u) : 0 < PowerExtension.real.pow u p :=
  Real.rpow_pos_of_pos h p

theorem real_pow_ne_zero {u : ℝ} (p : ℝ) (h : 0 < u) : PowerExtension.real.pow u p ≠ 0 :=
  (Real.rpow_pos_of_pos h p).ne'

theorem real_rootDefined_iff (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [FieldInterpretation.real, intValue?_eq_some_iff]

theorem real_lnDefined_iff_and_ln_eq (u : ℝ) : (FieldInterpretation.real.lnDefined u ↔ 0 < u) ∧
    FieldInterpretation.real.ln u = Real.log u :=
  ⟨Iff.rfl, rfl⟩

theorem real_root_zero : FieldInterpretation.real.root 0 2 = 0 := Real.sqrt_zero

theorem real_root_ne_zero {u : ℝ} (h : 0 < u) : FieldInterpretation.real.root u 2 ≠ 0 :=
  (Real.sqrt_pos.2 h).ne'

theorem real_interpretation_functions_eq : FieldInterpretation.real.sin = Real.sin ∧ FieldInterpretation.real.cos = Real.cos ∧
    FieldInterpretation.real.tan = Real.tan ∧ FieldInterpretation.real.fn .cot = Real.cot ∧ FieldInterpretation.real.fn .sec = RealFunctions.sec ∧
    FieldInterpretation.real.fn .csc = RealFunctions.csc ∧ FieldInterpretation.real.fn .sinh = Real.sinh ∧
    FieldInterpretation.real.fn .cosh = Real.cosh ∧ FieldInterpretation.real.fn .tanh = Real.tanh ∧
    FieldInterpretation.real.fn .coth = RealFunctions.coth ∧ FieldInterpretation.real.fn .sech = RealFunctions.sech ∧
    FieldInterpretation.real.fn .csch = RealFunctions.csch := by
  simp [FieldInterpretation.real]

theorem real_interpretation_functions_defined_iff (x : ℝ) : (FieldInterpretation.real.tanDefined x ↔ Real.cos x ≠ 0) ∧
    (FieldInterpretation.real.fnDefined .cot x ↔ Real.sin x ≠ 0) ∧
    (FieldInterpretation.real.fnDefined .csc x ↔ Real.sin x ≠ 0) ∧
    (FieldInterpretation.real.fnDefined .sec x ↔ Real.cos x ≠ 0) ∧
    (FieldInterpretation.real.fnDefined .coth x ↔ Real.sinh x ≠ 0) ∧
    (FieldInterpretation.real.fnDefined .csch x ↔ Real.sinh x ≠ 0) ∧
    FieldInterpretation.real.fnDefined .sinh x ∧ FieldInterpretation.real.fnDefined .cosh x ∧
    FieldInterpretation.real.fnDefined .tanh x ∧ FieldInterpretation.real.fnDefined .sech x := by
  simp [FieldInterpretation.real]

theorem sin_one_pos : 0 < Real.sin 1 :=
  Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])

theorem sinh_one_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos

theorem trig_and_hyperbolic_at_one_pos : 0 < Real.tan 1 ∧ 0 < Real.cot 1 ∧ 0 < RealFunctions.sec 1 ∧ 0 < RealFunctions.csc 1 ∧
    0 < Real.tanh 1 ∧ 0 < RealFunctions.coth 1 ∧ 0 < RealFunctions.sech 1 ∧ 0 < RealFunctions.csch 1 := by
  have h1 := sin_one_pos
  have h2 := Real.cos_one_pos
  have h3 := sinh_one_pos
  have h4 := Real.cosh_pos 1
  rw [Real.tan_eq_sin_div_cos, Real.cot_eq_cos_div_sin, Real.tanh_eq_sinh_div_cosh, RealFunctions.sec, RealFunctions.csc,
    RealFunctions.coth, RealFunctions.sech, RealFunctions.csch, Real.tanh_eq_sinh_div_cosh]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

/-- Decide whether a concrete expression of a rule is defined over `ℝ`. -/
macro "real_defined" "[" ts:Lean.Parser.Tactic.simpLemma,* "]"
    l:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| norm_num [$ts,*, List.lookup, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    real_lt, real_pow_two_and_pow_neg_one_and_pow_one, real_pow_zero, add_pos_real, add_ne_zero_of_pos_real, nonneg_of_pos, real_one_pow,
    real_pow_pos, real_powDefined_iff, real_pow_ne_zero, real_rootDefined_iff, real_lnDefined_iff_and_ln_eq, real_root_ne_zero,
    real_root_zero, real_interpretation_functions_eq, real_interpretation_functions_defined_iff, sin_one_pos, Real.cos_one_pos, sinh_one_pos, Real.cosh_pos,
    trig_and_hyperbolic_at_one_pos.1, trig_and_hyperbolic_at_one_pos.2.1, trig_and_hyperbolic_at_one_pos.2.2.1, trig_and_hyperbolic_at_one_pos.2.2.2.1, trig_and_hyperbolic_at_one_pos.2.2.2.2,
    Real.sin_lt one_pos, sin_one_pos.ne', Real.cos_one_pos.ne', sinh_one_pos.ne'] $[$l]?)

end OSR.FractionalPower.RealCounterexample

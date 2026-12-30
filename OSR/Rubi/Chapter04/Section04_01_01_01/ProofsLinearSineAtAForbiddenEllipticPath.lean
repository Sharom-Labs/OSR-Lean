module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules008To032
import OSR.Toolkit.Elliptic
import OSR.Toolkit.RealPowers
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Filter Topology

private noncomputable def ellipticSample (s : String) : ℝ :=
  if s = "c" then Real.pi / 2 + 2 * Real.pi else if s = "b" then 2 else 1

private theorem positive_far_sine : ∀ᶠ x : ℝ in 𝓝 0,
    0 < 1 + 2 * Real.sin (Real.pi / 2 + 2 * Real.pi + x) := by
  have H : Continuous (fun x : ℝ => 1 + 2 * Real.sin (Real.pi / 2 + 2 * Real.pi + x)) := by fun_prop
  exact H.continuousAt.eventually (Ioi_mem_nhds (by norm_num [Real.sin_add_two_pi]))

private theorem bad_real_elliptic_path : ¬ RealEllipticDomain Real.pi (4 / 3) := by
  intro h
  have hh := h (1/2) (by norm_num : (1/2 : ℝ) ∈ Set.Icc 0 1)
  rw [show (1/2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.sin_pi_div_two] at hh
  norm_num at hh

local macro "elliptic_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, ellipticSample, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    Expr.args, Function.update, realWithHeads_pow, pow_defined_iff_real, Real.rpow_neg_one, intValue?_eq_some_iff])

/-- With `a=1`, `b=2` and phase `5π/2`, the source is positive but the written real elliptic path crosses a negative radicand. -/
theorem rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm_path_counterexample :
    ¬ rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have H := EllipticEHeadHasItsMeaning.real hE
  have hD := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm) rfl ellipticSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> elliptic_values [one_mul]
  · filter_upwards [positive_far_sine] with x hx
    have hq := Real.sqrt_pos.2 hx
    elliptic_values [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm, hx, hx.le, hq.ne']
  · intro h
    have hφ : (1 / 2 : ℝ) * (Real.pi / 2 + 2 * Real.pi + -(Real.pi * (1 / 2))) = Real.pi := by ring
    norm_num [rubi04_01_01_01Rule023SqrtOfLinearInSinClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, H.dom, ellipticSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Expr.args, Function.update, realWithHeads_pow, Real.rpow_neg_one, hφ] at h
    exact bad_real_elliptic_path (((H.dom _ _).1 h.2).resolve_left (by norm_num))

/-- With `a=1`, `b=2` and phase `5π/2`, the source is positive but the written real elliptic path crosses a negative radicand. -/
theorem rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm_path_counterexample :
    ¬ rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.HoldsForAllExponentsWithHeads rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have H := EllipticFHeadHasItsMeaning.real hE
  have hD := h.2 E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm) rfl ellipticSample (0 : ℝ) ?_ ?_ ?_ hD
  · intro c hc
    simp only [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> elliptic_values [one_mul]
  · filter_upwards [positive_far_sine] with x hx
    have hq := Real.sqrt_pos.2 hx
    elliptic_values [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, hx, hx.le, hq.ne']
  · intro h
    have hφ : (1 / 2 : ℝ) * (Real.pi / 2 + 2 * Real.pi + -(Real.pi * (1 / 2))) = Real.pi := by ring
    norm_num [rubi04_01_01_01Rule031OneOverSqrtOfLinearInSinClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, H.dom, ellipticSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, Expr.args, Function.update, realWithHeads_pow, Real.rpow_neg_one, hφ] at h
    exact bad_real_elliptic_path ((H.dom _ _).1 h.2)

end OSR.Rubi

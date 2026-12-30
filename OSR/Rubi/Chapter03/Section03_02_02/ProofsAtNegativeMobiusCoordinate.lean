module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

/-! # Negative real coordinates in logarithmic Möbius substitutions -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def negativeCoordinateSample (s : String) : ℝ :=
  if s = "m" then 1/2 else if s = "q" then -(5/2) else if s = "n" then 2 else if s = "mn" then -2
  else if s = "c" ∨ s = "i" then -1 else if s = "B" then 0 else 1

private theorem half_not_intCast (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro h
  have h' : (2 : ℝ) * (k : ℝ) = 1 := by rw [← h]; norm_num
  have hk : (2 : ℤ) * k = 1 := by exact_mod_cast h'
  omega

private theorem eventually_negative_coordinate_chart :
    ∀ᶠ v : ℝ in 𝓝 0, 0 < 1+v ∧ 0 < 1-v ∧ v-1 ≠ 0 := by
  filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num) (show (0 : ℝ) < 1 by norm_num)] with w hw
  exact ⟨by linarith [hw.1], by linarith [hw.2], by linarith [hw.2]⟩

local macro "negative_coord" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, negativeCoordinateSample, ConditionHoldsWithPowers, DefinedWithPowers, Expr.closed, evalWithPowers,
     FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, intValue?_eq_some_iff, Real.rpow_neg_one,
     Real.rpow_two, Real.rpow_ofNat, Real.rpow_one, substitutedValueAtWithPowers])

/-- The release tests do not make the substituted coordinate positive. -/
def rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted : CalculusRule :=
  { rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution with
    id := "integration.rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted"
    legacyId := none
    conditions := rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution.conditions.take 4 }

def rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- At `x=0` the source weights are positive, but the written coordinate is `-1` at order `m=1/2`. -/
theorem rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted_not_holds_real :
    ¬ rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl negativeCoordinateSample 0 ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 E hE)
  · intro i hi
    simp only [r, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, List.take_succ_cons, List.take_zero,
      List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;>
      negative_coord [show ∃ k : ℤ, (2 : ℝ) = ↑k from ⟨2, by norm_num⟩]
  · filter_upwards [eventually_negative_coordinate_chart] with w hw
    rcases hw with ⟨ha,hb,hc⟩
    have hc' : -1 + w ≠ 0 := by simpa only [sub_eq_add_neg, add_comm] using hc
    have hb' : 0 < 1 + -w := by linarith
    have hi (u : ℝ) : ∃ k : ℤ, (2 : ℝ) = ↑k ∧ (k < 0 → u ≠ 0) := ⟨2, by norm_num⟩
    have hj : ∃ k : ℤ, (-2 : ℝ) = ↑k ∧ (k < 0 → -1 + w ≠ 0) := ⟨-2, by norm_num [hc']⟩
    negative_coord [r, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, ha, hb', hc', hi, hj, Real.rpow_neg]
    exact ⟨Or.inr ⟨ha.ne', ⟨2, by norm_num⟩⟩, sq_pos_of_ne_zero (mul_ne_zero ha.ne' (inv_ne_zero hc'))⟩
  · negative_coord [r, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitutionAsPrinted, rubi03_02_02Rule005TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearSubstitution, half_not_intCast, div_eq_mul_inv]

/-- The release tests do not make the substituted coordinate positive. -/
def rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted : CalculusRule :=
  { rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with
    id := "integration.rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted"
    legacyId := none
    conditions := rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution.conditions.take 6 ++ [.gt (.var "n") (.int 0)] }

def rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted.heads : List HeadSemantics := []

/-- At `x=0` the source weights are positive, but the written coordinate is `-1` at order `m=1/2`. -/
theorem rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted_not_holds_real :
    ¬ rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted.HoldsForAllExponentsWithHeads rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl negativeCoordinateSample 0 ?_ ?_
    (r.integrals.head (by decide)) (List.head_mem _) ?_ (h.2 E hE)
  · intro i hi
    simp only [r, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, List.take_succ_cons, List.take_zero,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      negative_coord [show ∃ k : ℤ, (2 : ℝ) = ↑k from ⟨2, by norm_num⟩]
  · filter_upwards [eventually_negative_coordinate_chart] with w hw
    rcases hw with ⟨ha,hb,hc⟩
    have hc' : -1 + w ≠ 0 := by simpa only [sub_eq_add_neg, add_comm] using hc
    have hb' : 0 < 1 + -w := by linarith
    have hi (u : ℝ) : ∃ k : ℤ, (2 : ℝ) = ↑k ∧ (k < 0 → u ≠ 0) := ⟨2, by norm_num⟩
    have hj : ∃ k : ℤ, (-2 : ℝ) = ↑k ∧ (k < 0 → -1 + w ≠ 0) := ⟨-2, by norm_num [hc']⟩
    negative_coord [r, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, ha, hb', hc', hi, hj, Real.rpow_neg]
    exact ⟨Or.inr ⟨-2, by norm_num⟩, sq_pos_of_ne_zero hc'⟩
  · negative_coord [r, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionAsPrinted, rubi03_02_02Rule006TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution, half_not_intCast, div_eq_mul_inv]

end OSR.Rubi

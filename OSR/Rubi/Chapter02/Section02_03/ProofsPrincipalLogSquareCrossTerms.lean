module

public import Mathlib.Data.String.Basic
public import OSR.Rubi.Chapter02.Section02_03.ProofsIntegralCrossTermsOfLogSquares
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.FractionalPower.TrinomialToolkit
import OSR.Rubi.Chapter02.Section02_03.ProofsRules059To091AndUnreleasedRule107OfExpOfSquareOfLinearInLogOfLinearPowerByRewriting
import OSR.Toolkit.PowerSplit

@[expose] public section

/-! # Integral cross terms with principal constant powers in logarithm squares -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

local notation "R" => rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting
local notation "S" => rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut

local macro "read_log_square" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut,
    rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting,
    CalculusRule.restrictedBody, CalculusRule.bodyOffCuts, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith, Expr.varList, Expr.closed,
    FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_one, neg_one_mul,
    -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] $[$loc]?)

private theorem log_square_scaled_power {e h u v m n : ℂ} (k : ℤ) (he : e ≠ 0)
    (hm : (∃ j : ℤ, m = j) ∨ FieldInterpretation.complex.lt 0 (h * e⁻¹))
    (heq : v = h * e⁻¹ * u) (hv : PowerExtension.complex.powDefined v m)
    (hu : PowerExtension.complex.powDefined u n) :
    PowerExtension.complex.powDefined u (m + n * k) ∧
      h ^ m * (e ^ m)⁻¹ * u ^ (m + n * k) = v ^ m * (u ^ n) ^ k := by
  have L := PowerDerivativeLaws.complex
  have hu0 := L.ne_zero _ _ hu
  have hv0 := L.ne_zero _ _ hv
  have hh := left_ne_zero_of_mul (left_ne_zero_of_mul (heq ▸ hv0))
  have key : PowerExtension.complex.powDefined u m ∧ v ^ m = h ^ m * (e ^ m)⁻¹ * u ^ m := by
    rcases hm with ⟨j, rfl⟩ | hpos
    · refine ⟨L.int_defined _ _ hu0, ?_⟩
      rw [heq, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast,
        mul_zpow, mul_zpow, inv_zpow]
    · have hq := mul_ne_zero hh (inv_ne_zero he)
      have hd := powDefined_pos_mul_complex _ _ m (inv_pos_complex _ hpos) hv
      rw [heq, inv_mul_cancel_left₀ hq] at hd
      have H (w : ℂ) : ((h * e⁻¹) * w) ^ m = (h * e⁻¹) ^ m * w ^ m := by
        refine Complex.mul_cpow ?_ m
        rw [Complex.arg_eq_zero_iff.2 ⟨hpos.2.2.le, hpos.2.1⟩, zero_add]
        exact ⟨Complex.neg_pi_lt_arg w, Complex.arg_le_pi w⟩
      have hp : h ^ m = (h * e⁻¹) ^ m * e ^ m := by simpa only [inv_mul_cancel_right₀ he] using H e
      refine ⟨hd, ?_⟩
      rw [heq, H, hp, mul_inv_cancel_right₀ (Complex.cpow_ne_zero_iff.mpr (.inl he))]
  have ha := complex_defined_and_pow_add_mul_int u m n k key.1 hu
  refine ⟨ha.1, ?_⟩
  have hav : u ^ (m + n * k) = u ^ m * (u ^ n) ^ k := ha.2
  rw [hav, key.2, mul_assoc (h ^ m * (e ^ m)⁻¹)]

private theorem principal_log_square_step {a b c e f h F m n u v : ℂ} (k : ℤ)
    (hk : 2 * a * b * f * Complex.log F = (k : ℂ)) (hF : F ≠ 0) (he : e ≠ 0)
    (hm : (∃ j : ℤ, m = j) ∨ FieldInterpretation.complex.lt 0 (h * e⁻¹))
    (heq : v = h * e⁻¹ * u) (hv : PowerExtension.complex.powDefined v m)
    (hu : PowerExtension.complex.powDefined u n) (hn : c * u ^ n ≠ 0) :
    PowerExtension.complex.powDefined u (m + 2 * a * b * f * n * Complex.log F) ∧
      (h ^ m * c ^ (2 * a * b * f * Complex.log F) * (e ^ m)⁻¹) *
      (u ^ (m + 2 * a * b * f * n * Complex.log F) *
        Complex.exp (Complex.log F * (a ^ 2 * f + b ^ 2 * f * Complex.log (c * u ^ n) ^ 2))) =
      v ^ m * F ^ (f * (a + b * Complex.log (c * u ^ n)) ^ 2) := by
  have hs : F ^ (f * (a + b * Complex.log (c * u ^ n)) ^ 2) =
      (c * u ^ n) ^ (2 * a * b * f * Complex.log F) *
        Complex.exp (Complex.log F * (a ^ 2 * f + b ^ 2 * f * Complex.log (c * u ^ n) ^ 2)) := by
    rw [Complex.cpow_def_of_ne_zero hF, Complex.cpow_def_of_ne_zero hn, ← Complex.exp_add]
    congr 1
    ring
  have hExp : m + 2 * a * b * f * n * Complex.log F = m + n * k := by linear_combination n * hk
  rw [hs, hExp, hk, Complex.cpow_intCast, Complex.cpow_intCast, mul_zpow]
  have hS := log_square_scaled_power k he hm heq hv hu
  refine ⟨hS.1, ?_⟩
  linear_combination c ^ k * Complex.exp (Complex.log F * (a ^ 2 * f + b ^ 2 * f * Complex.log (c * u ^ n) ^ 2)) * hS.2

set_option maxHeartbeats 500000 in
theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads (rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads) S .complex := by
  refine ⟨rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_holds_off_all_cuts.1,
    fun E _ => ⟨fun h => absurd rfl h, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  intro env hc t hF
  have hC := hc
  simp only [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
  read_log_square at hC hF ⊢
  obtain ⟨heg, ⟨hF0, k, hk⟩, hm, hh, he⟩ := hC
  have hG (v : ℂ) : env "g" + env "h" * v = env "h" * (env "e")⁻¹ * (env "d" + env "e" * v) := by
    field_simp
    linear_combination heg
  have hhm : (∃ j : ℤ, env "m" = j) ∨ FieldInterpretation.complex.lt 0 (env "h" * (env "e")⁻¹) :=
    hm.imp (fun ⟨j, hj⟩ => ⟨j, (intValue?_eq_some_iff _ _).1 hj⟩) And.right
  have hp := hF.mono fun v hv => principal_log_square_step k ((intValue?_eq_some_iff _ _).1 hk)
    hF0 he hhm (hG v) hv.1 hv.2.1.1 hv.2.1.2
  refine ⟨(hp.and hF).mono (fun v ⟨hp, hv⟩ => ⟨⟨hF0, hp.1⟩, hF0, hv.2.1⟩), ?_⟩
  intro Φ hΦ
  have hc0 := left_ne_zero_of_mul hF.self_of_nhds.2.1.2
  exact ⟨.of_forall (fun _ => ⟨⟨hh, hF0, hc0⟩, he, Complex.cpow_ne_zero_iff.mpr (.inl he)⟩),
    (hΦ.const_mul _).congr_deriv hp.self_of_nhds.2⟩
set_option maxHeartbeats 500000 in
theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads (rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.heads) R .complex := by
  refine ⟨rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting_holds_off_all_cuts.1,
    fun E _ => ⟨?_, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  · intro _ env hc t hF
    have hC := hc
    simp only [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_log_square at hC hF ⊢
    obtain ⟨_, _, _, _, hc0, he, hn⟩ := hC
    let U (v : ℂ) := env "d" + env "e" * v
    let Z (v : ℂ) := env "c" * U v ^ env "n"
    have L := PowerDerivativeLaws.complex
    have dZ {v : ℂ} (hp : PowerExtension.complex.powDefined (U v) (env "n")) :
        ∃ q ≠ 0, HasDerivAt Z q v := by
      have hU : HasDerivAt U (env "e") v := by
        simpa only [mul_one] using ((hasDerivAt_id' v).const_mul (env "e")).const_add (env "d")
      have hp0 := L.ne_zero _ _ hp
      have hq0 : U v ^ (env "n" - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hp0)
      exact ⟨_, mul_ne_zero hc0 (mul_ne_zero (mul_ne_zero hn hq0) he),
        (((L.deriv _ _ hp).comp v hU).const_mul (env "c"))⟩
    obtain ⟨q, hq, hd⟩ := dZ hF.self_of_nhds.2.1.1
    refine ((frequently_mem_slitPlane_of_hasDerivAt hd hq).and_eventually hF.eventually_nhds).mono fun v hv => ?_
    obtain ⟨_, _, hz⟩ := dZ hv.2.self_of_nhds.2.1.1
    refine (hv.2.and (hz.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hv.1))).mono fun w hw => ?_
    exact ⟨hw.1, hw.1.2.1.1, .inr (.inl hw.2)⟩
  · intro env hc t hF
    have hC := hc
    simp only [rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_log_square at hC hF ⊢
    obtain ⟨heg, ⟨hF0, k, hk⟩, hm, hh, hc0, he, _⟩ := hC
    have hG (v : ℂ) : env "g" + env "h" * v = env "h" * (env "e")⁻¹ * (env "d" + env "e" * v) := by
      field_simp
      linear_combination heg
    have hhm : (∃ j : ℤ, env "m" = j) ∨ FieldInterpretation.complex.lt 0 (env "h" * (env "e")⁻¹) :=
      hm.imp (fun ⟨j, hj⟩ => ⟨j, (intValue?_eq_some_iff _ _).1 hj⟩) And.right
    have hp := hF.mono fun v hv => principal_log_square_step k ((intValue?_eq_some_iff _ _).1 hk)
      hF0 he hhm (hG v) hv.1.1 hv.1.2.1.1 hv.1.2.1.2
    refine ⟨(hp.and hF).mono (fun v ⟨hp, hv⟩ => ⟨⟨hF0, hp.1⟩, hv.1.2.1, hF0⟩), ?_⟩
    intro Φ hΦ
    rw [Complex.cpow_def_of_ne_zero (x := env "F") hF0] at hΦ
    exact ⟨.of_forall (fun _ => ⟨⟨hh, hF0, hc0⟩, he, Complex.cpow_ne_zero_iff.mpr (.inl he)⟩),
      (hΦ.const_mul _).congr_deriv hp.self_of_nhds.2⟩
/-- Principal values also admit `F = h = e = -1`, with `d = g = 3` and `x = 1`. -/
theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut_negative_scalar_instance :
    let env : String → ℂ := fun k => if k = "a" then 0 else if k ∈ ["F", "h", "e"] then -1
      else if k ∈ ["d", "g"] then 3 else 1
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewritingAcrossLogCut.heads ∧
      (∀ c ∈ (S).conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex (S).varyingVariables env (S).body := by
  refine ⟨HeadInterpretation.none, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  read_log_square
  norm_num [FieldInterpretation.complex, Complex.slitPlane, intValue?_eq_some_iff]

/-- Principal values also admit `F = h = e = -1`, with `d = g = 3` and `x = 1`. -/
theorem rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting_negative_scalar_instance :
    let env : String → ℂ := fun k => if k = "a" then 0 else if k ∈ ["F", "h", "e"] then -1
      else if k ∈ ["d", "g"] then 3 else 1
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi02_03Rule090LinearPowerTimesExpOfSquareOfLinearInLogOfLinearPowerRewriting.heads ∧
      (∀ c ∈ (R).conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex (R).varyingVariables env (R).body := by
  refine ⟨HeadInterpretation.none, fun _ h => False.elim (List.not_mem_nil h), ?_⟩
  read_log_square
  norm_num [FieldInterpretation.complex, Complex.slitPlane, intValue?_eq_some_iff]

end OSR.Rubi

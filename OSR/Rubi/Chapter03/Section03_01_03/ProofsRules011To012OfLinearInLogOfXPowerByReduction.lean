module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_03.StatedRules003To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutLogarithm
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- complex: counterexample at the branch cut of the principal logarithm: at d = q = b = c = n = 1 and the other metavariables 0 the integrand log x is defined near x = -1, but the result contains x log x/3 and jumps across the cut (Lean theorem quadPowLog_counterexample_complex). -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_not_holds_complex_integer_exponents : ¬ rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.Holds .complex := by
  show ¬ ReductionHolds FieldInterpretation.complex "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals
  obtain ⟨Φ, hΦd⟩ : ∃ Φ : String → ℂ → ℂ, Φ = fun h w =>
      w * (((rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals.lookup h).map
        (eval FieldInterpretation.complex (Function.update (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ) "x" (-1)))).getD 0) := ⟨_, rfl⟩
  refine Toolkit.not_reductionHolds_of_result_not_continuousAt (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ) (-1) ?_ ?_ Φ ?_ ?_
  · norm_num [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one]
  · filter_upwards [eventually_ne_nhds (by norm_num : (-1 : ℂ) ≠ 0)] with v hv
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, hv]
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    and_intros
    all_goals (simp [hΦd, List.lookup]; exact hasDerivAt_mul_const _)
  · have hfun : (fun v => eval FieldInterpretation.complex (assignmentWithIntegralValues (fun s => if s = "d" ∨ s = "q" ∨ s = "b" ∨ s = "c" ∨ s = "n" then 1 else 0 : String → ℂ)
        (rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals.map (·.1)) Φ "x" v) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result) = fun w => (fun w l => w * l * (2 + 1)⁻¹) w (Complex.log w) + (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) w := by
      funext w
      simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_zero, Toolkit.intValue_one, Toolkit.intValue_two, Toolkit.intValue_neg_one, Toolkit.intValue_complex_two_add_neg_one]
      try ring
    rw [hfun]
    exact Toolkit.not_continuousAt_comp_log_add_of_jump (fun w l => w * l * (2 + 1)⁻¹) (by fun_prop) (by
      intro h
      apply mul_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) Complex.I_ne_zero
      linear_combination (-3 / 2 : ℂ) * h)
      (fun w => -((2 + 1)⁻¹ * Φ "I1" w) + 2 * (2 + 1)⁻¹ * Φ "I2" w) (by simp only [hΦd]; fun_prop)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- Integration by parts for `(d + e x²)^q (a + b log(c xⁿ))`, `q ≥ 1`, over ℝ. -/
theorem rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction_holds_real_integer_exponents : rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.conditions rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body
    rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.result rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.integrals
  intro env hc t hF
  have hgq := hc (.gt (.var "q") (.int 0)) (by simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction])
  simp only [Condition.Holds, Defined, eval, FieldInterpretation.real, true_and] at hgq
  rcases hkq : intValue? (env "q") with _ | q
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn] at h
  have hq : 0 < q := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq] at hgq; exact_mod_cast hgq
  have hq1 : intValue? (env "q" + -1) = some (q - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; push_cast; ring)
  have h2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hm1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hq1n : ¬ q - 1 < 0 := by omega
  have hqn : ¬ q < 0 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h2q : (2 : ℝ) * q + 1 ≠ 0 := (by linarith : (0 : ℝ) < 2 * q + 1).ne'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction.body →
      (n < 0 → w ≠ 0) ∧ 0 < env "c" * w ^ n := by
    intro w h
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, hkn, hkq, hqn, h2] at h
    exact h
  have h2q' : 2 * env "q" + 1 ≠ 0 := by rw [Toolkit.eq_intCast_of_intValue_eq_some hkq]; exact h2q
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      obtain ⟨h1, h1'⟩ := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkn, hkq, hq1, hqn, hq1n, h2]
      try exact ⟨h1, h1'⟩
  · filter_upwards [hF] with w hw
    obtain ⟨h1, h1'⟩ := hD w hw
    simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, Defined, eval, FieldInterpretation.real, assignmentWithIntegralValues, hkn, hkq, hqn, h2, hm1, h2q']
    try exact ⟨h1, h1'⟩
  · simp only [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    obtain ⟨-, hc0⟩ := hD t hF.self_of_nhds
    set Q : ℝ → ℝ := fun w => env "d" + env "e" * w ^ 2 with hQdef
    set L : ℝ → ℝ := fun w => env "a" + env "b" * Real.log (env "c" * w ^ n) with hLdef
    have hQ : HasDerivAt Q (env "e" * ((2 : ℕ) * t ^ (2 - 1))) t :=
      ((hasDerivAt_pow 2 t).const_mul _).const_add _
    have hQq : HasDerivAt (fun w => Q w ^ q) ((q : ℝ) * Q t ^ (q - 1) *
        (env "e" * ((2 : ℕ) * t ^ (2 - 1)))) t :=
      (hasDerivAt_zpow q (Q t) (Or.inr hq.le)).comp t hQ
    have hL : HasDerivAt L (env "b" * ((n : ℝ) / t)) t :=
      ((Toolkit.hasDerivAt_log_monomial _ t n hc0).const_mul _).const_add _
    have key := (((((hasDerivAt_id t).mul hQq).mul hL).mul_const (2 * env "q" + 1)⁻¹).add
      (hΦ1.const_mul (-1 * env "b" * env "n" * (2 * env "q" + 1)⁻¹))).add
      (hΦ2.const_mul (2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹))
    convert key using 1
    · funext w
      simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkn, hkq, h2, hm1, hQdef, hLdef]
    · simp [rubi03_01_03Rule011QuadraticBinomialPowerTimesLinearInLogOfXPowerReduction, eval, FieldInterpretation.real, hkn, hkq, hq1, h2, hm1, hQdef, hLdef]
      have e1 := Toolkit.mul_intCast_div_self_of_monomial_pos _ t n hc0
      have hI := mul_inv_cancel₀ h2q
      simp only [Toolkit.eq_intCast_of_intValue_eq_some hkn, Toolkit.eq_intCast_of_intValue_eq_some hkq]
      generalize (2 * (q : ℝ) + 1)⁻¹ = J at hI ⊢
      generalize env "a" + env "b" * Real.log (env "c" * t ^ n) = B
      obtain ⟨j, rfl⟩ : ∃ j : ℕ, q = (j : ℤ) + 1 := ⟨(q - 1).toNat, by omega⟩
      rw [add_sub_cancel_right, show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
        zpow_natCast, zpow_natCast] at *
      push_cast at hI ⊢
      linear_combination (-((env "d" + env "e" * t ^ 2) ^ (j + 1) * B)) * hI +
        (-(env "b" * (env "d" + env "e" * t ^ 2) ^ (j + 1) * J)) * e1

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.conditions rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.body rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.result rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + e * x ^ 2) (e := 3 * 2⁻¹) (r := I.root (d + e * x ^ 2) 2
      * (d + e * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hn2 : d * I.root (d + e * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + e * x ^ 2) 2 = d * I.root (d + e * x ^ 2) 2 by ring]
    exact mul_ne_zero (H4) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨hr1, (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))⟩, ⟨⟨⟨⟨H6, H7⟩, hr1, hn2⟩, H4⟩,
      fun _ => FunctionHasDerivativeAt.ln lc H7 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hx3 : I.root (d + e * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx4 : d + e * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize I.root (d + e * x ^ 2) 2 = X2 at *
  generalize I.ln (c * X1) = X3 at *
  generalize eD1 : d + e * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads], fun E _ =>
    rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (LogDerivativeLaws.real_with_heads E)⟩

/-- Off the branch cuts, over ℂ. -/
theorem rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts (by decide) (by simp [AllHeadsHaveMeaning, rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction.heads])
    (fun _ _ => branchCutsAreThin_of_moves (by decide))
    fun E _ => rubi03_01_03Rule012LinearInLogOfXPowerOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws (InterpretationLaws.complex_away_from_log_cut E) (LogDerivativeLaws.complex_away_from_log_cut E)

end

end OSR.Rubi

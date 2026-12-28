module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedAbsoluteValues
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.EllipticReal
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule

@[expose] public section

/-! # Absolute factors of a quartic power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem signed_power_shift_near {Q : ℝ → ℝ} {p k t : ℝ}
    (hQ : ContinuousAt Q t) (hF : 0 < Q t ∨ Q t ≠ 0 ∧ ∃ j : ℤ, p = j)
    (h : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, p = j) :
    ∃ K : ℝ, ∀ᶠ x in 𝓝 t, (0 < Q x ∨ Q x ≠ 0 ∧ ∃ j : ℤ, p = j) →
      (0 < Q x ∨ Q x ≠ 0 ∧ ∃ j : ℤ, p + -1 * k = j) ∧ Q x ≠ 0 ∧
      Q x ^ (p + -1 * k) = K * |Q x| ^ (p + -1 * k) ∧ Q x ^ p = K * |Q x| ^ p := by
  rcases h with ⟨j, rfl⟩ | h
  · obtain ⟨K, hK⟩ := eventually_rpow_eq_const_mul_abs_rpow hQ hF
    refine ⟨K, hK.mono fun x ⟨hz, hp⟩ hx => ?_⟩
    have he : (-1 : ℝ) * (2 * (j : ℝ)) = ((-(j+j) : ℤ) : ℝ) := by push_cast; ring
    obtain ⟨hd, hv⟩ := rpow_add_of_defined hx (.inr ⟨hz, -(j+j), he⟩)
    refine ⟨hd, hz, ?_, hp⟩
    have hJ : Even (-(j+j)) := (Even.add_self j).neg
    rw [hv, hp, Real.rpow_add (abs_pos.2 hz), ← mul_assoc]
    have he' : (-1 : ℝ) * 2 * (j : ℝ) = ((-(j+j) : ℤ) : ℝ) := by rw [mul_assoc, he]
    simp only [he', Real.rpow_intCast, hJ.zpow_abs, mul_assoc]
  · have hpos := hF.resolve_right (fun hh => h hh.2)
    refine ⟨1, (hQ.eventually_const_lt hpos).mono fun x hp _ => ?_⟩
    simp [abs_of_pos hp, hp, hp.ne']

/-- Only the shift sign matters once the monomial scales have a source value. -/
def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:3"
  conditions := [.defined (.fn "k" (.args [(.var "q")])),
    .or (.int (.fn "k" (.args [(.var "q")]))) (.nint (.var "q")),
    .or (.int (.app2 .mul (.fn "k" (.args [(.var "q")])) (.pow (.int 2) (.int (-1))))) (.nint (.var "q"))] }

def rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_04Rule005TwoXPowersTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, true_and, and_true, Real.rpow_natCast, pow_four_real] at hc hF ⊢
  obtain ⟨hk, _, hb⟩ := hc
  let Q := fun x : ℝ => e * x ^ 2
  have hS : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, q = j := by
    rcases hb with ⟨_, j, hj⟩ | hj
    · exact .inl ⟨j, by linarith⟩
    · exact .inr hj
  obtain ⟨K, hK⟩ := signed_power_shift_near (Q := Q) (t := t)
    (by dsimp [Q]; fun_prop) hF.self_of_nhds.1.2 hS
  refine ⟨K * (|e| ^ q * (|f| ^ (2*q))⁻¹), hK.mono fun x hx ⟨⟨hU,hQ⟩,hV⟩ => ?_⟩
  obtain ⟨hr, hn, hvalr, hvalq⟩ := hx hQ
  let U := f * x
  change e * x ^ 2 ≠ 0 at hn
  have he := left_ne_zero_of_mul hn
  have hX : x ≠ 0 := by intro hh; exact hn (by simp [hh])
  have hUne : U ≠ 0 := ne_zero_of_rpow_defined hU
  have hf := left_ne_zero_of_mul hUne
  have hpU := abs_pos.2 hUne
  have hpE := abs_pos.2 he
  have hpF := abs_pos.2 hf
  have hscale (s : ℝ) : |Q x| ^ s = |e| ^ s * (|f| ^ (2*s))⁻¹ * |U| ^ (2*s) := by
    rw [abs_rpow_eq_exp hn, abs_rpow_eq_exp he, abs_rpow_eq_exp hf, abs_rpow_eq_exp hUne,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    dsimp [Q, U]
    rw [Real.log_mul he (pow_ne_zero 2 hX), Real.log_mul hf hX, Real.log_pow]
    congr 1
    ring
  let r := q + -1 * k
  have eR : 2 * r = 2*q + -2*k := by dsimp [r]; ring
  have hden := mul_ne_zero (Real.rpow_pos_of_pos hpF (2*k)).ne' (Real.rpow_pos_of_pos hpU (2*q + -2*k)).ne'
  refine ⟨⟨⟨hU, hV⟩, .inl hpU⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨hk,.inl hpE⟩, hk, hr⟩, ⟨⟨hk,.inl hpF⟩,hk,.inl hpU⟩, hden⟩
  · change |e| ^ k * (Q x) ^ r * (|f| ^ (2*k) * |U| ^ (2*q + -2*k))⁻¹ = _
    rw [hvalr, hscale]
    change |e| ^ k * (K * (|e| ^ r * (|f| ^ (2*r))⁻¹ * |U| ^ (2*r))) * _ = _
    rw [← eR, show q = k+r by dsimp [r]; ring, Real.rpow_add hpE,
      show 2*(k+r) = 2*k + 2*r by ring, Real.rpow_add hpF, mul_inv, mul_inv]
    field_simp [(Real.rpow_pos_of_pos hpF (2*k)).ne', (Real.rpow_pos_of_pos hpF (2*r)).ne', (Real.rpow_pos_of_pos hpU (2*r)).ne']
    rw [Real.rpow_neg hpE.le, show k+r = q by dsimp [r]; ring]
    field_simp [(Real.rpow_pos_of_pos hpE k).ne']
  · change _ = U ^ m * (Q x) ^ q * (a + b * x ^ 2 + c * x ^ 4) ^ p
    rw [hvalq, hscale]; ring

/-- Only the shift sign matters once the monomial scales have a source value. -/
def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:4"
  conditions := [.defined (.fn "k" (.args [(.var "q")])),
    .or (.int (.fn "k" (.args [(.var "q")]))) (.nint (.var "q")),
    .or (.int (.app2 .mul (.fn "k" (.args [(.var "q")])) (.pow (.int 2) (.int (-1))))) (.nint (.var "q"))] }

def rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_04Rule006TwoXPowersTimesQuarticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "e" = e, env "f" = f, env "m" = m, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [q] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, true_and, and_true, Real.rpow_natCast, pow_four_real] at hc hF ⊢
  obtain ⟨hk, _, hb⟩ := hc
  let Q := fun x : ℝ => e * x ^ 2
  have hS : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, q = j := by
    rcases hb with ⟨_, j, hj⟩ | hj
    · exact .inl ⟨j, by linarith⟩
    · exact .inr hj
  obtain ⟨K, hK⟩ := signed_power_shift_near (Q := Q) (t := t)
    (by dsimp [Q]; fun_prop) hF.self_of_nhds.1.2 hS
  refine ⟨K * (|e| ^ q * (|f| ^ (2*q))⁻¹), hK.mono fun x hx ⟨⟨hU,hQ⟩,hV⟩ => ?_⟩
  obtain ⟨hr, hn, hvalr, hvalq⟩ := hx hQ
  let U := f * x
  change e * x ^ 2 ≠ 0 at hn
  have he := left_ne_zero_of_mul hn
  have hX : x ≠ 0 := by intro hh; exact hn (by simp [hh])
  have hUne : U ≠ 0 := ne_zero_of_rpow_defined hU
  have hf := left_ne_zero_of_mul hUne
  have hpU := abs_pos.2 hUne
  have hpE := abs_pos.2 he
  have hpF := abs_pos.2 hf
  have hscale (s : ℝ) : |Q x| ^ s = |e| ^ s * (|f| ^ (2*s))⁻¹ * |U| ^ (2*s) := by
    rw [abs_rpow_eq_exp hn, abs_rpow_eq_exp he, abs_rpow_eq_exp hf, abs_rpow_eq_exp hUne,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    dsimp [Q, U]
    rw [Real.log_mul he (pow_ne_zero 2 hX), Real.log_mul hf hX, Real.log_pow]
    congr 1
    ring
  let r := q + -1 * k
  have eR : 2 * r = 2*q + -2*k := by dsimp [r]; ring
  have hden := mul_ne_zero (Real.rpow_pos_of_pos hpF (2*k)).ne' (Real.rpow_pos_of_pos hpU (2*q + -2*k)).ne'
  refine ⟨⟨⟨hU, hV⟩, .inl hpU⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨⟨hk,.inl hpE⟩, hk, hr⟩, ⟨⟨hk,.inl hpF⟩,hk,.inl hpU⟩, hden⟩
  · change |e| ^ k * (Q x) ^ r * (|f| ^ (2*k) * |U| ^ (2*q + -2*k))⁻¹ = _
    rw [hvalr, hscale]
    change |e| ^ k * (K * (|e| ^ r * (|f| ^ (2*r))⁻¹ * |U| ^ (2*r))) * _ = _
    rw [← eR, show q = k+r by dsimp [r]; ring, Real.rpow_add hpE,
      show 2*(k+r) = 2*k + 2*r by ring, Real.rpow_add hpF, mul_inv, mul_inv]
    field_simp [(Real.rpow_pos_of_pos hpF (2*k)).ne', (Real.rpow_pos_of_pos hpF (2*r)).ne', (Real.rpow_pos_of_pos hpU (2*r)).ne']
    rw [Real.rpow_neg hpE.le, show k+r = q by dsimp [r]; ring]
    field_simp [(Real.rpow_pos_of_pos hpE k).ne']
  · change _ = U ^ m * (Q x) ^ q * (a + c * x ^ 4) ^ p
    rw [hvalq, hscale]; ring

end OSR.Rubi

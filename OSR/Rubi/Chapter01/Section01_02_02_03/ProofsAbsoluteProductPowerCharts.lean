module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedAbsoluteValues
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

/-- The absolute factors accept any shift on the positive branch and even shifts on the signed branch. -/
def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrected with
  id := "integration.rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:4"
  conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .or (.int (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.int 2) (.int (-1))))) (.nint (.var "p"))] }

def rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_03Rule004QuadraticBinomialPowerTimesQuarticPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, true_and, and_true, Real.rpow_natCast, pow_four_real] at hc hF ⊢
  obtain ⟨hk, _, hb⟩ := hc
  let Q := fun x : ℝ => b * x ^ 2 + c * x ^ 4
  let U := fun x : ℝ => x ^ 2
  let V := fun x : ℝ => b + c * x ^ 2
  have eQ (x : ℝ) : Q x = U x * V x := by
    dsimp [Q, U, V]
    ring
  have hS : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, p = j := by
    rcases hb with ⟨_, j, hj⟩ | hj
    · exact .inl ⟨j, by linarith⟩
    · exact .inr hj
  obtain ⟨K, hK⟩ := signed_power_shift_near (Q := Q) (t := t)
    (by dsimp [Q]; fun_prop) hF.self_of_nhds.2 hS
  refine ⟨K, hK.mono fun x hx ⟨hW, hQ⟩ => ?_⟩
  obtain ⟨hr, hn, hvalr, hvalp⟩ := hx hQ
  rw [eQ] at hn
  have hpu := abs_pos.2 (left_ne_zero_of_mul hn)
  have hpv := abs_pos.2 (right_ne_zero_of_mul hn)
  have habs (s : ℝ) : |Q x| ^ s = |U x| ^ s * |V x| ^ s := by
    rw [eQ, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  let r := p + -1 * k
  have hU (s : ℝ) : |U x| ^ s = |x| ^ (2 * s) := by
    dsimp [U]
    rw [abs_pow, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg _)]
  have hpu' : 0 < |x| := by
    have h := left_ne_zero_of_mul hn
    exact abs_pos.2 (fun hx => h (by simp [U, hx]))
  rw [habs, hU, show 2 * (p + -1*k) = 2*p + -2*k by ring] at hvalr
  rw [habs, hU] at hvalp
  have hden := mul_ne_zero (Real.rpow_pos_of_pos hpu' (2*p + -2*k)).ne' (Real.rpow_pos_of_pos hpv r).ne'
  refine ⟨⟨⟨hW, Or.inl hpu'⟩, Or.inl hpv⟩, ?_, ?_, ?_⟩
  · exact ⟨⟨hk,hr⟩, ⟨⟨hk, Or.inl hpu'⟩, hk, Or.inl hpv⟩, hden⟩
  · change (Q x) ^ r * _ = K
    rw [hvalr, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  · rw [show b * x ^ 2 + c * x ^ 4 = Q x from rfl, hvalp]
    ring

/-- The absolute factors accept any shift on the positive branch and even shifts on the signed branch. -/
def rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:9"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .or (.int (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_03Version4_16Rule009QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, true_and, and_true, Real.rpow_natCast, pow_four_real] at hc hF ⊢
  obtain ⟨hb0, hk, _, hb, hd, he⟩ := hc
  let Q := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℝ => d + e * x ^ 2
  let V := fun x : ℝ => a * d⁻¹ + c * x ^ 2 * e⁻¹
  have eQ (x : ℝ) : Q x = U x * V x := by
    dsimp [Q, U, V]
    field_simp
    linear_combination -x ^ 2 * hb0
  have hS : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, p = j := by
    rcases hb with ⟨_, j, hj⟩ | hj
    · exact .inl ⟨j, by linarith⟩
    · exact .inr hj
  obtain ⟨K, hK⟩ := signed_power_shift_near (Q := Q) (t := t)
    (by dsimp [Q]; fun_prop) hF.self_of_nhds.2 hS
  refine ⟨K, hK.mono fun x hx ⟨hW, hQ⟩ => ?_⟩
  obtain ⟨hr, hn, hvalr, hvalp⟩ := hx hQ
  rw [eQ] at hn
  have hpu := abs_pos.2 (left_ne_zero_of_mul hn)
  have hpv := abs_pos.2 (right_ne_zero_of_mul hn)
  have habs (s : ℝ) : |Q x| ^ s = |U x| ^ s * |V x| ^ s := by
    rw [eQ, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  let r := p + -1 * k
  rw [habs] at hvalr hvalp
  have hden := mul_ne_zero (Real.rpow_pos_of_pos hpu r).ne' (Real.rpow_pos_of_pos hpv r).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hW, Or.inl hpu⟩, ⟨hd, he⟩, Or.inl hpv⟩
  · exact ⟨⟨hk,hr⟩, ⟨⟨hk, Or.inl hpu⟩, ⟨hd, he⟩, hk, Or.inl hpv⟩, hden⟩
  · change (Q x) ^ r * _ = K
    rw [hvalr, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  · rw [show a + b * x ^ 2 + c * x ^ 4 = Q x from rfl, hvalp]
    ring

/-- The absolute factors accept any shift on the positive branch and even shifts on the signed branch. -/
def rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected with
  id := "integration.rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:10"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .defined (.fn "k" (.args [(.var "p")])),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.nint (.var "p")),
    .or (.int (.app2 .mul (.fn "k" (.args [(.var "p")])) (.pow (.int 2) (.int (-1))))) (.nint (.var "p")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

def rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrectedOnRealPowerDomain, rubi01_02_02_03Version4_16Rule010QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingCorrected, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "k" [p] = k at *
  simp only [realWithHeads_pow_eq, realWithHeads_pow_defined_iff, withHeadInterpretation_abs,
    withHeadInterpretation_abs_defined, true_and, and_true, Real.rpow_natCast, pow_four_real] at hc hF ⊢
  obtain ⟨hb0, hk, _, hb, hd, he⟩ := hc
  let Q := fun x : ℝ => a + c * x ^ 4
  let U := fun x : ℝ => d + e * x ^ 2
  let V := fun x : ℝ => a * d⁻¹ + c * x ^ 2 * e⁻¹
  have eQ (x : ℝ) : Q x = U x * V x := by
    dsimp [Q, U, V]
    field_simp
    linear_combination -x ^ 2 * hb0
  have hS : (∃ j : ℤ, k = 2 * j) ∨ ¬ ∃ j : ℤ, p = j := by
    rcases hb with ⟨_, j, hj⟩ | hj
    · exact .inl ⟨j, by linarith⟩
    · exact .inr hj
  obtain ⟨K, hK⟩ := signed_power_shift_near (Q := Q) (t := t)
    (by dsimp [Q]; fun_prop) hF.self_of_nhds.2 hS
  refine ⟨K, hK.mono fun x hx ⟨hW, hQ⟩ => ?_⟩
  obtain ⟨hr, hn, hvalr, hvalp⟩ := hx hQ
  rw [eQ] at hn
  have hpu := abs_pos.2 (left_ne_zero_of_mul hn)
  have hpv := abs_pos.2 (right_ne_zero_of_mul hn)
  have habs (s : ℝ) : |Q x| ^ s = |U x| ^ s * |V x| ^ s := by
    rw [eQ, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
  let r := p + -1 * k
  rw [habs] at hvalr hvalp
  have hden := mul_ne_zero (Real.rpow_pos_of_pos hpu r).ne' (Real.rpow_pos_of_pos hpv r).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ⟨⟨hW, Or.inl hpu⟩, ⟨hd, he⟩, Or.inl hpv⟩
  · exact ⟨⟨hk,hr⟩, ⟨⟨hk, Or.inl hpu⟩, ⟨hd, he⟩, hk, Or.inl hpv⟩, hden⟩
  · change (Q x) ^ r * _ = K
    rw [hvalr, mul_assoc, mul_inv_cancel₀ hden, mul_one]
  · rw [show a + c * x ^ 4 = Q x from rfl, hvalp]
    ring

end OSR.Rubi

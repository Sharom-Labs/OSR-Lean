module

public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewriting
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.ProofsVersion4_16Rules035To036OfLinear
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowerValues

@[expose] public section
noncomputable section

/-! # Real factor domains for the product of affine factors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_weighted_power_split {u v z q p : ℝ}
    (hu : PowerExtension.real.powDefined u q) (hz : PowerExtension.real.powDefined z p)
    (e : z = u * v) (h : (∃ n : ℤ, p = n) ∨ 0 < u) :
    PowerExtension.real.powDefined u (q + p) ∧ PowerExtension.real.powDefined v p ∧
      PowerExtension.real.pow u (q + p) * PowerExtension.real.pow v p =
        PowerExtension.real.pow u q * PowerExtension.real.pow z p := by
  let K := PowerDerivativeLaws.real
  rcases h with ⟨n, rfl⟩ | huP
  · have hv := right_ne_zero_of_mul (e ▸ K.ne_zero _ _ hz)
    refine ⟨K.defined_add_int n hu, K.int_defined _ n hv, ?_⟩
    rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hu), K.pow_int, K.pow_int, e, mul_zpow, mul_assoc]
  · by_cases hp : ∃ n : ℤ, p = n
    · obtain ⟨n, rfl⟩ := hp
      have hv := right_ne_zero_of_mul (e ▸ K.ne_zero _ _ hz)
      refine ⟨K.defined_add_int n hu, K.int_defined _ n hv, ?_⟩
      rw [K.pow_add_int _ _ _ (K.ne_zero _ _ hu), K.pow_int, K.pow_int, e, mul_zpow, mul_assoc]
    · have hzP := ((real_pow_defined_iff z p).1 hz).resolve_right (fun h => hp h.2)
      have hvP := pos_of_mul_pos_right (e ▸ hzP) huP.le
      refine ⟨.inl huP, .inl hvP, ?_⟩
      simp only [real_pow_eq, Real.rpow_add huP, e, Real.mul_rpow huP.le hvP.le, mul_assoc]

/-- The normalized factors must share the sign branch of the original real power. -/
def rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:20"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.ge (.int 0) (.var "c"))),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.ge (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.pow (.pow (.var "e") (.int 2)) (.int (-1))))))] }

theorem rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain_holds_real :
    rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain, rubi01_02_01_03Version4_16Rule020LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p, env "f" = f, env "g" = g at *
  obtain ⟨hq, hd, he, hC, hB⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have hfac : a + b * x + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  have h : (∃ j : ℤ, p = j) ∨ 0 < d + e * x := by
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    · refine .inr ?_
      by_cases hm : ∃ j : ℤ, m = j
      · have hc : c ≤ 0 := by
          rcases (hC.resolve_left hp).resolve_left (fun hh => hh hm) with hh | hh
          · exact le_of_lt hh
          · exact le_of_eq hh.symm
        have hb : c * d * (e ^ 2)⁻¹ ≤ a * d⁻¹ := by
          have hb := (hB.resolve_left hp).resolve_left (fun hh => hh hm)
          simp only [hd, he, pow_ne_zero 2 he, not_false_eq_true, true_and] at hb
          rcases hb with hh | hh
          · exact le_of_lt hh
          · exact le_of_eq hh.symm
        have hpQ := ((real_pow_defined_iff _ _).1 h2).resolve_right (fun hh => hp hh.2)
        by_contra! hU
        have hf : a * d⁻¹ + c * e⁻¹ * x = (c * (e ^ 2)⁻¹) * (d + e * x) +
            (a * d⁻¹ - c * d * (e ^ 2)⁻¹) := by field_simp; ring
        have hV : 0 ≤ a * d⁻¹ + c * e⁻¹ * x := by
          rw [hf]
          exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (inv_nonneg.2 (sq_nonneg _))) hU) (sub_nonneg.2 hb)
        exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hU hV)) (hfac ▸ hpQ)
      · exact ((real_pow_defined_iff _ _).1 h1).resolve_right (fun hh => hm hh.2)
  obtain ⟨hU, hV, hv⟩ := real_weighted_power_split h1 h2 hfac h
  refine ⟨by tauto, ?_⟩
  linear_combination (f + g * x) * hv


/-- The normalized factors must share the sign branch of the original real power. -/
def rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:36"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "g"))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0),
    .or (.int (.var "p")) (.ge (.int 0) (.var "c")),
    .or (.int (.var "p")) (.ge (.app2 .mul (.var "a") (.pow (.var "f") (.int (-1)))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.pow (.pow (.var "g") (.int 2)) (.int (-1)))))] }

theorem rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain_holds_real :
    rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingOnRealFactorDomain, rubi01_02_01_03Version4_16Rule036LinearPowerTimesLinearTimesQuadraticPowerRewritingNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "a" = a, env "b" = b, env "c" = c,
      env "p" = p at *
  obtain ⟨hq, hf0, hg, hC, hB⟩ := hc
  obtain ⟨h1, h2⟩ := hF
  have hfac : a + b * x + c * x ^ 2 = (f + g * x) * (a * f⁻¹ + c * g⁻¹ * x) := by
    field_simp
    linear_combination -x * hq
  have h : (∃ j : ℤ, p = j) ∨ 0 < f + g * x := by
    by_cases hp : ∃ j : ℤ, p = j
    · exact .inl hp
    · refine .inr ?_
      have hc : c ≤ 0 := by
        rcases hC.resolve_left hp with hh | hh
        · exact le_of_lt hh
        · exact le_of_eq hh.symm
      have hb : c * f * (g ^ 2)⁻¹ ≤ a * f⁻¹ := by
        have hb := hB.resolve_left hp
        simp only [hf0, hg, pow_ne_zero 2 hg, not_false_eq_true, true_and] at hb
        rcases hb with hh | hh
        · exact le_of_lt hh
        · exact le_of_eq hh.symm
      have hpQ := ((real_pow_defined_iff _ _).1 h2).resolve_right (fun hh => hp hh.2)
      by_contra! hU
      have hf : a * f⁻¹ + c * g⁻¹ * x = (c * (g ^ 2)⁻¹) * (f + g * x) +
          (a * f⁻¹ - c * f * (g ^ 2)⁻¹) := by field_simp; ring
      have hV : 0 ≤ a * f⁻¹ + c * g⁻¹ * x := by
        rw [hf]
        exact add_nonneg (mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hc (inv_nonneg.2 (sq_nonneg _))) hU) (sub_nonneg.2 hb)
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hU hV)) (hfac ▸ hpQ)
  have hL : PowerExtension.real.powDefined (f + g * x) 1 :=
    PowerDerivativeLaws.real.defined_one (left_ne_zero_of_mul (hfac ▸ PowerDerivativeLaws.real.ne_zero _ _ h2))
  obtain ⟨hU, hV, hv⟩ := real_weighted_power_split hL h2 hfac h
  rw [add_comm (1 : ℝ)] at hU
  refine ⟨by tauto, ?_⟩
  rw [PowerDerivativeLaws.real.pow_one, add_comm (1 : ℝ)] at hv

  linear_combination PowerExtension.real.pow (d + e * x) m * hv


end OSR.Rubi

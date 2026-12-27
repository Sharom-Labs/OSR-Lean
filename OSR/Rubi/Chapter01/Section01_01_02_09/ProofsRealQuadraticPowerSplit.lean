module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section

/-! # Real powers of a quadratic split into two linear factors -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For real powers, defined factors suffice: either the exponent is integral,
or both bases are positive. -/
private theorem pow_mul_of_real_factors {u v p : ℝ} (hu : PowerExtension.real.powDefined u p)
    (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p = PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  have hnu := PowerDerivativeLaws.real.ne_zero _ _ hu
  have hnv := PowerDerivativeLaws.real.ne_zero _ _ hv
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    simp only [PowerDerivativeLaws.real.pow_int, mul_zpow, and_true]
    exact PowerDerivativeLaws.real.int_defined _ k (mul_ne_zero hnu hnv)
  · have up := hu.resolve_right fun h => hp h.2
    have vp := hv.resolve_right fun h => hp h.2
    exact ⟨.inl (mul_pos up vp), Real.mul_rpow up.le vp.le⟩

def rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct : CalculusRule := { rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p.m:5"
  conditions := [.eq (.var "m") (.var "n"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0)] }

theorem rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct_holds_real : rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewritingDefinedRealProduct, rubi01_01_02_09Rule005TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [PowerDerivativeLaws.real.pow_two] at *
  obtain ⟨rfl, hrel⟩ := hcs
  obtain ⟨⟨hL, hM⟩, hA⟩ := hF
  have hs (x : ℝ) : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by
    linear_combination -x * hrel
  have hp (x : ℝ) := pow_mul_of_real_factors (u := c + d * x) (v := e + f * x) (p := m)
  simp only [hs]
  refine ⟨⟨(hL.and hM).mono fun x h => (hp x h.1 h.2).1, hA⟩, fun Φ h3 => ?_⟩
  rwa [(hp t hL.self_of_nhds hM.self_of_nhds).2] at h3

def rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower : CalculusRule := { rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2)))
      (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "a") (.int 0))),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "c") (.int 0))),
    .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower_holds_real : rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower.HoldsForAllExponents .real := by
  have L := InterpretationLawsNearPoint.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingSplitRealQuadraticPower, rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, ha0, hc0, H1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hpBranch : (∃ k : ℤ, p = k) ∨ FieldInterpretation.real.lt 0 (c + d * x) := by
    rcases ha0 with hp | hm | ha
    · exact .inl hp
    · exact .inr (H10.resolve_right fun h => hm h.2)
    · rcases hc0 with hp | hm | hc
      · exact .inl hp
      · exact .inr (H10.resolve_right fun h => hm h.2)
      have hj := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x)
        (-(b * c) / d ^ 2) c p
        (.inr ⟨by rw [show -(b * c) / d ^ 2 = (-(b * c ^ 2) / d ^ 2) * c⁻¹ by field_simp];
                  exact L.lt_mul _ _ ha (L.lt_inv _ hc), hc⟩) (by field_simp; ring)
      obtain h := (hj.1.1 (hs_1 ▸ H12)).2
      exact h.elim .inr fun ht => .inl ht.2
  obtain ⟨hdp, hdp', hmul⟩ := L.scale (c + d * x) (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
    p hpBranch (by rw [mul_comm, ← hs_1]; exact H12)
  have hp1 : PowerExtension.real.pow (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p =
      PowerExtension.real.pow (c + d * x) p *
        PowerExtension.real.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p := by
    rw [hs_1, mul_comm, hmul]
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := m + p) (r := PowerExtension.real.pow (c + d * x) m * PowerExtension.real.pow (c + d
      * x) p) 1 1 0 H10 hdp
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1, hp2.2]
  refine ⟨⟨⟨hp2.1, H11⟩, ⟨H1, H2⟩, hdp'⟩, ?_⟩
  ring

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Combining two real binomial powers with the same exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem pow_mul_of_real_binomial_factors {u v p : ℝ}
    (hu : PowerExtension.real.powDefined u p) (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p = PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    have hnu := PowerDerivativeLaws.real.ne_zero _ _ hu
    have hnv := PowerDerivativeLaws.real.ne_zero _ _ hv
    simpa only [PowerDerivativeLaws.real.pow_int, mul_zpow, and_true] using
      PowerDerivativeLaws.real.int_defined _ k (mul_ne_zero hnu hnv)
  · have up := hu.resolve_right fun h => hp h.2
    have vp := hv.resolve_right fun h => hp h.2
    exact ⟨.inl (mul_pos up vp), Real.mul_rpow up.le vp.le⟩

def rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct : CalculusRule := { rubi01_01_03_01Rule047TwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:47"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1"))
    (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)] }

theorem rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct_holds_real : rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule047TwoBinomialPowersRewritingDefinedRealProduct, rubi01_01_03_01Rule047TwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2, env "n" = n, env "p" = p
    at *
  have hr := hcs
  obtain ⟨⟨hN, hA⟩, -, hC⟩ := hF
  have hd (x : ℝ) (h : PowerExtension.real.powDefined x n) := Toolkit.pow_two_mul_eq_sq real_pow_add_mul_intCast h
  have e1 (y : ℝ) : (a1 + b1 * y) * (a2 + b2 * y) = a1 * a2 + b1 * b2 * y ^ 2 := by
    linear_combination y * hr
  have hp (x : ℝ) (h3 : PowerExtension.real.powDefined (a1 + b1 * PowerExtension.real.pow x n) p)
      (h4 : PowerExtension.real.powDefined (a2 + b2 * PowerExtension.real.pow x n) p) := pow_mul_of_real_binomial_factors h3 h4
  simp only [e1] at hp
  refine ⟨⟨hN.mono fun x h => (hd x h).1, ((hN.and hA).and hC).mono fun x h => ?_⟩, fun Φ h3 => ?_⟩
  · rw [(hd x h.1.1).2]
    exact (hp x h.1.2 h.2).1
  · convert h3 using 1
    rw [(hd t hN.self_of_nhds).2]
    exact (hp t hA.self_of_nhds hC.self_of_nhds).2.symm

end OSR.Rubi

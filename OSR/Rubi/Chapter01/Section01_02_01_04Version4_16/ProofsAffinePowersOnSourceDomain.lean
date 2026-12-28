module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.StatedVersion4_16Rules041To066OfTwoPowersOfLinearAndQuadraticPower
import OSR.FractionalPower.Toolkit
import OSR.Toolkit.RealPowerValues


@[expose] public section

/-! # Combining two real affine powers on the source domain

The coefficient balance reconstructs the quadratic from its affine factors.
There is no need to decide the signs of their intercepts ahead of time:

* For an integral common order, both bases are nonzero and integer powers multiply.
* For a nonintegral common order, both source powers already require positive bases.

The remaining quadratic power is not altered, so its original domain suffices.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

private theorem real_mul_pow {u v m : ℝ} (hu : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, m = k)
    (hv : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, m = k) :
    (0 < u * v ∨ u * v ≠ 0 ∧ ∃ k : ℤ, m = k) ∧
    PowerExtension.real.pow (u * v) m = PowerExtension.real.pow u m * PowerExtension.real.pow v m := by
  change _ ∧ (u * v) ^ m = u ^ m * v ^ m
  have hz : ∀ k : ℤ, m = k → (u * v) ^ m = u ^ m * v ^ m := by
    rintro k rfl
    simp only [Real.rpow_intCast, mul_zpow]
  rcases hu with hu | ⟨hu, k, hk⟩
  · rcases hv with hv | ⟨hv, k, hk⟩
    · exact ⟨Or.inl (mul_pos hu hv), Real.mul_rpow hu.le hv.le⟩
    · exact ⟨Or.inr ⟨mul_ne_zero hu.ne' hv, k, hk⟩, hz k hk⟩
  · exact ⟨Or.inr ⟨mul_ne_zero hu (hv.elim (fun h => h.ne') fun h => h.1), k, hk⟩, hz k hk⟩

/-- The original powers already force both varying factors positive when the common order is nonintegral. -/
def rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:51"
  conditions := [.eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain.conditions
    rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain.body rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain.result
      rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewritingOnSourcePowerDomain, rubi01_02_01_04Version4_16Rule051TwoLinearPowersTimesQuadraticPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (real_mul_pow h h').1
  rw [he, (real_mul_pow h1.self_of_nhds h2.self_of_nhds).2]

/-- The original powers already force both varying factors positive when the common order is nonintegral. -/
def rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain : CalculusRule := { rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:52"
  conditions := [.eq (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain_holds_real : rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.conditions
    rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.body rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.result
      rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain.integrals
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewritingOnSourcePowerDomain, rubi01_02_01_04Version4_16Rule052TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  simp only [Toolkit.real_pow_defined_iff, Toolkit.real_lt_iff] at *
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  obtain ⟨hmn, hE⟩ := hcs
  obtain rfl : m = n := by linarith
  have he : ∀ x : ℝ, d * f + e * g * x ^ 2 = (d + e * x) * (f + g * x) := by
    intro x
    linear_combination -x * hE
  refine ⟨⟨?_, h3⟩, fun Φ i => i.congr_deriv ?_⟩
  · filter_upwards [h1, h2] with x h h'
    rw [he]
    exact (real_mul_pow h h').1
  rw [he, (real_mul_pow h1.self_of_nhds h2.self_of_nhds).2]

end OSR.Rubi

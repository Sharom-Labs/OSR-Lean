module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules001To113
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Combining two real powers on their common domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct : CalculusRule := { rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting with
  id := "integration.rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p.m:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)] }

private theorem real_mul_defined_pow {u v p : ℝ}
    (hu : PowerExtension.real.powDefined u p) (hv : PowerExtension.real.powDefined v p) :
    PowerExtension.real.powDefined (u * v) p ∧
      PowerExtension.real.pow (u * v) p = PowerExtension.real.pow u p * PowerExtension.real.pow v p := by
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    refine ⟨PowerDerivativeLaws.real.int_defined _ k
      (mul_ne_zero (PowerDerivativeLaws.real.ne_zero _ _ hu) (PowerDerivativeLaws.real.ne_zero _ _ hv)), ?_⟩
    simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]
  · have hu' := hu.resolve_right fun h => hp h.2
    have hv' := hv.resolve_right fun h => hp h.2
    exact ⟨.inl (mul_pos hu' hv'), Real.mul_rpow hu'.le hv'.le⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (_ : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜,
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct.conditions rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct.body
      rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct.result rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct, rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "a1" = a1, env "a2" = a2, env "b1" = b1, env "b2" = b2 at *
  obtain ⟨⟨hX, hN, hA⟩, -, hC⟩ := hF
  have h2n (x : 𝕜) (h : P.powDefined x n) :
      P.powDefined x (2 * n) ∧ P.pow x (2 * n) = P.pow x n * P.pow x n := by
    have := combine x n n 1 h h
    rwa [zpow_one, show n + n * ((1 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at this
  have hs (x : 𝕜) (h : P.powDefined x n) : a1 * a2 + b1 * b2 * P.pow x (2 * n) =
      (a1 + b1 * P.pow x n) * (a2 + b2 * P.pow x n) := by
    rw [(h2n x h).2]
    linear_combination -P.pow x n * hcs
  have hp (x : 𝕜) := product a1 a2 b1 b2 (P.pow x n) p
  refine ⟨⟨hX, hN.mono fun x h => (h2n x h).1, (hN.and (hA.and hC)).mono fun x h =>
    (hs x h.1).symm ▸ (hp x h.2.1 h.2.2).1⟩, fun Φ h3 => ?_⟩
  convert h3 using 1
  rw [hs t hN.self_of_nhds, (hp t hA.self_of_nhds hC.self_of_nhds).2, mul_assoc]

theorem rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct_holds_real : rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct.HoldsForAllExponents .real :=
  rubi01_01_03_02Rule001XPowerTimesTwoBinomialPowersRewritingDefinedRealProduct_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    real_pow_add_mul_intCast (fun _ _ _ _ _ _ => real_mul_defined_pow)

end OSR.Rubi

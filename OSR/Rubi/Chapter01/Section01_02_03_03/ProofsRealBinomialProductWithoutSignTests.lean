module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules039To067AndVersion4_16Rules011To012WithPowersOfBinomialAndTrinomial
import OSR.FractionalPower.TrinomialToolkit
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers

@[expose] public section

/-! # Combining two real binomial powers with no sign test on their coefficients

For integral order, use the field identity for integer powers. For nonintegral
order, each original power is defined only at a positive base. Their product
is therefore positive too, and multiplication commutes with that real power.
The signs of the constant coefficients do not enter either argument.

This reasoning is specific to real powers: two complex bases off their cuts
can have a product on the cut, so this file does not extend the complex rule.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the power balances and the relation cancelling the linear cross term. -/
def rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct : CalculusRule :=
  { rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:64"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.var "non2") (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      .eq (.app2 .add (.app2 .mul (.var "d2") (.var "e1")) (.app2 .mul (.var "d1") (.var "e2"))) (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Release #64: `(d1 + e1 x^(n/2)) (d2 + e2 x^(n/2)) = d1 d2 + e1 e2 x^n`. -/
private theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ u v m : 𝕜, (¬∃ j : ℤ, m = j) → P.powDefined u m → P.powDefined v m →
      P.powDefined (u * v) m ∧ P.pow (u * v) m = P.pow u m * P.pow v m) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.conditions rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.body
      rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.result rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct, rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d1" = d1, env "e1" = e1, env "d2" = d2,
    env "e2" = e2, env "p" = p, env "q" = q, env "n" = n, env "n2" = n2, env "non2" = non2 at *
  obtain ⟨rfl, rfl, h0⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hY, hU⟩, -, hV⟩, ⟨hN, hN2⟩, hQ⟩ := hF
  have step (x : 𝕜) (hy : P.powDefined x (n * 2⁻¹)) (hu : P.powDefined
    (d1 + e1 * P.pow x (n * 2⁻¹)) q)
      (hv : P.powDefined (d2 + e2 * P.pow x (n * 2⁻¹)) q) :
      P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q ∧ P.pow (d1 * d2 + e1 * e2 * P.pow x n) q =
        P.pow (d1 + e1 * P.pow x (n * 2⁻¹)) q * P.pow (d2 + e2 * P.pow x (n * 2⁻¹)) q := by
    have h := (double_and_negative_power_values K combine hy).2.2.1
    rw [show 2 * (n * 2⁻¹) = n by field_simp] at h
    rw [h, show d1 * d2 + e1 * e2 * P.pow x (n * 2⁻¹) ^ 2 =
      (d1 + e1 * P.pow x (n * 2⁻¹)) * (d2 + e2 * P.pow x (n * 2⁻¹)) by
        linear_combination -P.pow x (n * 2⁻¹) * h0]
    by_cases hi : ∃ j : ℤ, q = j
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨K.int_defined _ j (mul_ne_zero (K.ne_zero _ _ hu) (K.ne_zero _ _ hv)),
        by simp only [K.pow_int, mul_zpow]⟩
    · exact product _ _ q hi hu hv
  have hW : ∀ᶠ x in 𝓝 t, P.powDefined (d1 * d2 + e1 * e2 * P.pow x n) q := by
    filter_upwards [hY, hU, hV] with x h₁ h₂ h₃ using (step x h₁ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [(step t hY.self_of_nhds hU.self_of_nhds hV.self_of_nhds).2]

theorem rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct_holds_real : rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int
    (fun u v m hm hu hv => by
      have hU := RealPowerIsDefined.pos hu hm
      have hV := RealPowerIsDefined.pos hv hm
      exact ⟨Or.inl (mul_pos hU hV), Real.mul_rpow hU.le hV.le⟩)

end

/-- The two base values are positive although one constant coefficient is negative. -/
example :
    let env : String → ℝ := fun key =>
      if key = "q" then 1/2 else if key = "d1" then -1 else if key = "n2" then 4
      else if key = "e1" ∨ key = "e2" ∨ key = "n" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting.conditions := by
  have hhalf : ¬ ∃ z : ℤ, (1/2 : ℝ) = z := by
    rintro ⟨z,hz⟩
    have h2 : ((2*z : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact (by omega : (2*z : ℤ) ≠ 1) (by exact_mod_cast h2)
  norm_num [rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewritingRealProduct, rubi01_02_03_03Rule064TwoBinomialPowersTimesTrinomialPowerRewriting, AllConditionsHold,
    ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_natCast, Real.rpow_neg_one, String.reduceEq, hhalf]

end OSR.Rubi

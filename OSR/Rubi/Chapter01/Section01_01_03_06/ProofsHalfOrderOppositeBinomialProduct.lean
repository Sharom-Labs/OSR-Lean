module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules001To039
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealRule
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Combining opposite binomial powers with a half-order coordinate -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The source powers already supply all signs needed to multiply their real bases. -/
def rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct : CalculusRule :=
  { rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting with
    id := "integration.rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r.m:39"
    conditions := [.eq (.var "n2") (.app2 .mul (.var "n") (.pow (.int (2)) (.int (-1)))), .eq (.app2 .add (.app2 .mul (.var "e2") (.var "f1")) (.app2 .mul (.var "e1") (.var "f2"))) (.int (0))] }

private theorem rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜,
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r) :
    ReductionHoldsForAllExponents I P "x"
      rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.conditions
      rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.body
      rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.result
      rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct,
     rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e1" = e1, env "e2" = e2, env "f1" = f1, env "f2" = f2,
    env "g" = g, env "m" = m, env "n" = n, env "n2" = n2,
    env "p" = p, env "q" = q, env "r" = r at *
  simp only [K.pow_neg_one] at *
  obtain ⟨rfl, h⟩ := hcs
  obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n * 2⁻¹, by field_simp⟩
  have hN2 : 2 * N * 2⁻¹ = N := by
    field_simp
  simp only [hN2] at *
  obtain ⟨⟨hXAC, hN, hD⟩, -, hE⟩ := hF
  have factor (x : 𝕜) (hx : P.powDefined x N) : e1 * e2 + f1 * f2 * P.pow x (2 * N) =
      (e1 + f1 * P.pow x N) * (e2 + f2 * P.pow x N) := by
    have h' := (combine x N N 1 hx hx).2
    rw [show N + N * ((1 : ℤ) : 𝕜) = 2 * N by push_cast; ring] at h'
    rw [h', zpow_one]
    linear_combination -P.pow x N * h
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (e1 * e2 + f1 * f2 * P.pow x (2 * N)) r := by
    filter_upwards [hN, hD, hE] with x h₁ h₂ h₃
    exact factor x h₁ ▸ (product _ _ _ _ _ _ h₂ h₃).1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  rw [factor t hN.self_of_nhds,
    (product _ _ _ _ _ _ hD.self_of_nhds hE.self_of_nhds).2]
  ring

theorem rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct_holds_real :
    rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.HoldsForAllExponents .real := by
  refine rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct_holds_of_laws
    FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast (fun _ _ _ _ _ _ hu hv => ?_)
  exact RealRule.mul_rpow hu hv

/-- A negative constant term is allowed when its full binomial is positive.

At `x = 1`, the chosen half-order monomial is `1`. The two binomials
are `-1 + 2 = 1` and `2 + 4 = 6`, so the cross term cancels and the
combined base is `6`. The old first sign test is false at order `1/2`.
-/
example :
    let env : String → ℝ := fun k =>
      if k = "e1" then -1 else if k = "f2" then 4 else
      if k = "f1" ∨ k = "e2" ∨ k = "n" then 2 else
      if k = "r" then 1 / 2 else 1
    AllConditionsHold .real .real env
        rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct.conditions ∧
      ¬ AllConditionsHold .real .real env
        rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting.conditions := by
  norm_num [rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewritingAtDefinedRealProduct,
    rubi01_01_03_06Rule039XPowerTimesFourBinomialPowersRewriting, AllConditionsHold, ConditionHolds,
    TermIsDefined, exprValue, FieldInterpretation.real, PowerExtension.real, Expr.closed,
    Real.rpow_neg_one, zpow_neg_one]
  intro k hk
  have h : (2 * k : ℤ) = 1 := by exact_mod_cast (show (2 : ℝ) * (k : ℝ) = 1 by linarith)
  omega

end OSR.Rubi

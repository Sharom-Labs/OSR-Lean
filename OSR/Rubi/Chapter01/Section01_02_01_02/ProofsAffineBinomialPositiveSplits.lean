module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules078To088AndUnreleasedRules129To137AndVersion4_16Rules001To002WithRootsOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Splitting an affine factor out of a quadratic binomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Factor at every order for which the power splits on the chosen branch. -/
def rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit : CalculusRule := { rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.conditions
      rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.body rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.result
      rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, hd, he⟩ := hcs
  have key : ∀ x : 𝕜, P.powDefined (d + e * x) m → P.powDefined (a + c * x ^ 2) p →
      P.powDefined (d + e * x) (m + p) ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
        P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
          P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    intro x hD hQ
    have hf := add_mul_sq_eq_mul_linear_factors h0 hd he x
    by_cases hp : ∃ n : ℤ, p = n
    · have hs := pow_add_mul_pow_eq_pow_mul_mul_pow K (m := m) hp (K.ne_zero _ _ hD) hf
      obtain ⟨n, rfl⟩ := hp
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hf ▸ K.ne_zero _ _ hQ)), hs⟩
    · have hn : ¬ ∃ n, I.toInt? p = some n := fun h => hp (exists_eq_intCast_of_toInt? h)
      exact S a c d e m p x h0 (h1.resolve_left hn) (h2.resolve_left hn) he hp hD hQ
  have hb := hF.1.and hF.2
  have hDp := hb.mono fun x hx => (key x hx.1 hx.2).1
  have hY := hb.mono fun x hx => (key x hx.1 hx.2).2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  rwa [(key t hF.1.self_of_nhds hF.2.self_of_nhds).2.2] at hΦ

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_real : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_off_all_cuts : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsOffAllCuts .complex :=
  rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_complex : rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_off_all_cuts


def rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit : CalculusRule := { rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:2"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "a") (.int 0))),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "d") (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit_holds_real :
    rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit, rubi01_02_01_02Version4_16Rule002LinearPowerTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, hd, he⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, PowerExtension.real.powDefined (d + e * x) (m + p) ∧
      PowerExtension.real.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      PowerExtension.real.pow (d + e * x) (m + p) * PowerExtension.real.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        PowerExtension.real.pow (d + e * x) m * PowerExtension.real.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x ⟨hD, hQ⟩ => ?_
    by_cases hp : ∃ n, FieldInterpretation.real.toInt? p = some n
    · obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
      have hfac := add_mul_sq_eq_mul_linear_factors h0 hd he x
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)),
        pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD) hfac⟩
    · have hp' : ¬ ∃ n : ℤ, p = n := fun ⟨n, hn⟩ =>
        hp ⟨n, (FieldInterpretation.real.toInt?_eq _ _).2 hn⟩
      by_cases hm : ∃ n, FieldInterpretation.real.toInt? m = some n
      · have hnm : ¬ ∀ n, ¬ FieldInterpretation.real.toInt? m = some n :=
          fun h => let ⟨n, hn⟩ := hm; h n hn
        exact splitsPower_real a c d e m p x h0 ((h1.resolve_left hp).resolve_left hnm)
          ((h2.resolve_left hp).resolve_left hnm) he hp' hD hQ
      · have hm' : ¬ ∃ n : ℤ, m = n := fun ⟨n, hn⟩ =>
          hm ⟨n, (FieldInterpretation.real.toInt?_eq _ _).2 hn⟩
        have hL : 0 < d + e * x := by
          simpa only [PowerExtension.real, hm', and_false, or_false] using hD
        have hQ' : 0 < a + c * x ^ 2 := by
          simpa only [PowerExtension.real, hp', and_false, or_false] using hQ
        have hfac := add_mul_sq_eq_mul_linear_factors h0 hd he x
        have hY : 0 < a * d⁻¹ + c * e⁻¹ * x :=
          (pos_iff_pos_of_mul_pos (hfac ▸ hQ')).mp hL
        refine ⟨Or.inl hL, Or.inl hY, ?_⟩
        change (d + e * x) ^ (m + p) * (a * d⁻¹ + c * e⁻¹ * x) ^ p =
          (d + e * x) ^ m * (a + c * x ^ 2) ^ p
        rw [hfac, Real.mul_rpow hL.le hY.le, Real.rpow_add hL]
        ring
  refine ⟨⟨key.mono fun x h => h.1, ⟨⟨Or.inl hd, Or.inl he⟩, key.mono fun x h => h.2.1⟩⟩, fun Φ hΦ => ?_⟩
  rwa [key.self_of_nhds.2.2] at hΦ

end OSR.Rubi

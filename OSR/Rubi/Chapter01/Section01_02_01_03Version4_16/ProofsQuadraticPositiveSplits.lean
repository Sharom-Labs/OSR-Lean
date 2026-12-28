module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.QuadraticToolkit
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules001To026WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_03Version4_16.StatedVersion4_16Rules027To054OfLinear
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Factoring a quadratic binomial at nonintegral orders -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- RUBI v4.16 #21: split the quadratic when the power is integral or the factors admit a common positive chart. -/
def rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit : CalculusRule := { rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
  (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.conditions
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.body rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.result
      rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, hd, he⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + p) ∧
      P.powDefined (a * d⁻¹ + c * e⁻¹ * x) p ∧
      P.pow (d + e * x) (m + p) * P.pow (a * d⁻¹ + c * e⁻¹ * x) p =
        P.pow (d + e * x) m * P.pow (a + c * x ^ 2) p := by
    refine (hF.1.and hF.2).mono fun x ⟨hD, hQ⟩ => ?_
    by_cases hp : ∃ n, I.toInt? p = some n
    · obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
      have hfac := add_mul_sq_eq_mul_linear_factors h0 hd he x
      exact ⟨K.defined_add_int n hD,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)),
        pow_add_mul_pow_eq_pow_mul_mul_pow K ⟨n, rfl⟩ (K.ne_zero _ _ hD) hfac⟩
    · exact S a c d e m p x h0 (h1.resolve_left hp) (h2.resolve_left hp) he
        (fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).2 hn⟩) hD hQ
  refine ⟨⟨key.mono fun x h => h.1, by tauto, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * key.self_of_nhds.2.2

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_real : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_off_all_cuts : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsOffAllCuts .complex :=
  rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_complex : rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_off_all_cuts

/-- RUBI v4.16 #37: split the quadratic when the power is integral or the factors admit a common positive chart. -/
def rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit : CalculusRule := { rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:37"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "f") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "g") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "f") (.int 0)),
    .ne (.var "f") (.int 0),
    .ne (.var "g") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (S : SplitsPower I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.conditions
      rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.body rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.result
      rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit, rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, h1, h2, hf, hg⟩ := hcs
  have key : ∀ᶠ x in 𝓝 t, P.powDefined (f + g * x) (p + 1) ∧
      P.powDefined (a * f⁻¹ + c * g⁻¹ * x) p ∧
      P.pow (f + g * x) (p + 1) * P.pow (a * f⁻¹ + c * g⁻¹ * x) p =
        (f + g * x) * P.pow (a + c * x ^ 2) p := by
    refine hF.2.mono fun x hQ => ?_
    have hfac := add_mul_sq_eq_mul_linear_factors h0 hf hg x
    have hL := left_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)
    by_cases hp : ∃ n, I.toInt? p = some n
    · obtain ⟨n, rfl⟩ := exists_eq_intCast_of_toInt? hp
      refine ⟨by exact_mod_cast K.int_defined _ (n + 1) hL,
        K.int_defined _ n (right_ne_zero_of_mul (hfac ▸ K.ne_zero _ _ hQ)), ?_⟩
      rw [K.pow_add_one _ hL, K.pow_int, K.pow_int, K.pow_int, hfac, mul_zpow]
      ring
    · have h := S a c f g 1 p x h0 (h1.resolve_left hp) (h2.resolve_left hp) hg
        (fun ⟨n, hn⟩ => hp ⟨n, (I.toInt?_eq _ _).2 hn⟩) (by simpa using K.int_defined _ 1 hL) hQ
      simpa [add_comm p 1, K.pow_one] using h
  have hA := key.mono fun _ h => h.1
  have hB := key.mono fun _ h => h.2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination -(P.pow (d + e * t) m) * key.self_of_nhds.2.2

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_real : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .real :=
  rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real splitsPower_real

theorem rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_complex : rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_03Version4_16Rule037LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnPositiveSplit_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex splitsPower_complex

/-- Over the reals a nonintegral source power already forces its affine base to be positive. -/
def rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit : CalculusRule := { rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x) (a+b x+c x^2)^p:21"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "a") (.int 0))),
    .or (.int (.var "p")) (.or (.nint (.var "m")) (.gt (.var "d") (.int 0))),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit_holds_real :
    rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewritingOnRealDefinedSplit, rubi01_02_01_03Version4_16Rule021LinearPowerTimesLinearTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env "m"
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
  refine ⟨⟨key.mono fun x h => h.1, by tauto, key.mono fun x h => h.2.1⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  linear_combination (-(f + g * t)) * key.self_of_nhds.2.2

end OSR.Rubi

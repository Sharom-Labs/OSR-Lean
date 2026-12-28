module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Real factor domains for quartics with quadratic weights -/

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

/-- When the quadratic factor is positive, no restriction on the quartic order is needed. -/
def rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingOnRealFactorDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:7"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.gt (.var "d") (.int 0))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.gt (.var "e") (.int 0)))] }

theorem rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingOnRealFactorDomain_holds_real : rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewritingOnRealFactorDomain, rubi01_02_02_03Version4_16Rule007QuadraticBinomialPowerTimesQuarticTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨h0, hd, he, hdP, heP⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hfac : ∀ x : ℝ, a + b * x ^ 2 + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) :=
    by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have h (x : ℝ) (hD : PowerExtension.real.powDefined (d + e * x ^ 2) q) :
      (∃ n : ℤ, p = n) ∨ 0 < d + e * x ^ 2 := by
    by_cases hp : ∃ n : ℤ, p = n
    · exact .inl hp
    · refine .inr ?_
      by_cases hq : ∃ n : ℤ, q = n
      · have hp' : ¬(∃ n, FieldInterpretation.real.toInt? p = some n) := by
          rintro ⟨n, hn⟩; exact hp ⟨n, (FieldInterpretation.real.toInt?_eq _ _).1 hn⟩
        obtain ⟨n, hn⟩ := hq
        have hq' := (FieldInterpretation.real.toInt?_eq _ _).2 hn
        have hd' : 0 < d := ((hdP.resolve_left hp').resolve_left (fun h => h n hq'))
        have he' : 0 < e := ((heP.resolve_left hp').resolve_left (fun h => h n hq'))
        exact add_pos_of_pos_of_nonneg hd' (mul_nonneg he'.le (sq_nonneg x))
      · exact ((real_pow_defined_iff _ _).1 hD).resolve_right (fun hx => hq hx.2)
  have hsplit := (hD.and hQ).mono fun x ⟨hxD, hxQ⟩ => real_weighted_power_split hxD hxQ (hfac x) (h x hxD)
  have hpD := hsplit.mono fun _ hx => add_comm q p ▸ hx.1
  have hpY := hsplit.mono fun _ hx => hx.2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  simpa only [add_comm q p] using hsplit.self_of_nhds.2.2.symm


/-- When the quadratic factor is positive, no restriction on the quartic order is needed. -/
def rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingOnRealFactorDomain : CalculusRule := { rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting with
  id := "integration.rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingOnRealFactorDomain"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.gt (.var "d") (.int 0))),
    .or (.int (.var "p")) (.or (.nint (.var "q")) (.gt (.var "e") (.int 0)))] }

theorem rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingOnRealFactorDomain_holds_real : rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingOnRealFactorDomain.HoldsForAllExponents .real := by
  let K := PowerDerivativeLaws.real
  intro env hcs t hF
  simp [rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewritingOnRealFactorDomain, rubi01_02_02_03Version4_16Rule008QuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p"
    = p, env "q" = q at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨h0, hd, he, hdP, heP⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hfac : ∀ x : ℝ, a + c * x ^ 4 = (d + e * x ^ 2) * (a * d⁻¹ + c * e⁻¹ * x ^ 2) := by
    intro x
    field_simp
    linear_combination (-x ^ 2) * h0
  have h (x : ℝ) (hD : PowerExtension.real.powDefined (d + e * x ^ 2) q) :
      (∃ n : ℤ, p = n) ∨ 0 < d + e * x ^ 2 := by
    by_cases hp : ∃ n : ℤ, p = n
    · exact .inl hp
    · refine .inr ?_
      by_cases hq : ∃ n : ℤ, q = n
      · have hp' : ¬(∃ n, FieldInterpretation.real.toInt? p = some n) := by
          rintro ⟨n, hn⟩; exact hp ⟨n, (FieldInterpretation.real.toInt?_eq _ _).1 hn⟩
        obtain ⟨n, hn⟩ := hq
        have hq' := (FieldInterpretation.real.toInt?_eq _ _).2 hn
        have hd' : 0 < d := ((hdP.resolve_left hp').resolve_left (fun h => h n hq'))
        have he' : 0 < e := ((heP.resolve_left hp').resolve_left (fun h => h n hq'))
        exact add_pos_of_pos_of_nonneg hd' (mul_nonneg he'.le (sq_nonneg x))
      · exact ((real_pow_defined_iff _ _).1 hD).resolve_right (fun hx => hq hx.2)
  have hsplit := (hD.and hQ).mono fun x ⟨hxD, hxQ⟩ => real_weighted_power_split hxD hxQ (hfac x) (h x hxD)
  have hpD := hsplit.mono fun _ hx => add_comm q p ▸ hx.1
  have hpY := hsplit.mono fun _ hx => hx.2.1
  refine ⟨by tauto, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  simpa only [add_comm q p] using hsplit.self_of_nhds.2.2.symm


end OSR.Rubi

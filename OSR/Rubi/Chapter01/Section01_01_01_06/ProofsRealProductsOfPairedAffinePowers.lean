module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_01_06.StatedRules001To007
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerIdentities

@[expose] public noncomputable section

/-! # Multiply paired real affine powers on their source domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem real_power_product {E : HeadInterpretation ℝ} {s t p : ℝ}
    (hs : (PowerExtension.realWithHeads E).powDefined s p)
    (ht : (PowerExtension.realWithHeads E).powDefined t p) :
    (PowerExtension.realWithHeads E).powDefined (s * t) p ∧
      (PowerExtension.realWithHeads E).pow (s * t) p =
        (PowerExtension.realWithHeads E).pow s p * (PowerExtension.realWithHeads E).pow t p := by
  refine ⟨powDefined_mul_real hs ht, ?_⟩
  change (s * t) ^ p = s ^ p * t ^ p
  rcases hs with hs | ⟨_, j, rfl⟩
  · rcases ht with ht | ⟨_, j, rfl⟩
    · exact Real.mul_rpow hs.le ht.le
    · simp only [Real.rpow_intCast, mul_zpow]
  · simp only [Real.rpow_intCast, mul_zpow]

private theorem shifted_real_power {E : HeadInterpretation ℝ} {s m k : ℝ}
    (h : (PowerExtension.realWithHeads E).powDefined s m)
    (hk : (∃ j : ℤ, k = j) ∨ ¬∃ j : ℤ, m = j) :
    (PowerExtension.realWithHeads E).powDefined s (m + -1 * k) := by
  rcases h with h | ⟨h, j, hj⟩
  · exact .inl h
  · obtain ⟨l, hl⟩ := hk.resolve_right (fun h => h ⟨j, hj⟩)
    exact .inr ⟨h, j - l, by rw [hj, hl]; push_cast; ring⟩

/-- The two affine powers can be multiplied wherever both source powers exist. -/
def rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain : CalculusRule := { rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting with
  id := "integration.rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "m") (.var "n")] }

noncomputable def rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.heads : List HeadSemantics := []

theorem rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain_holds_real :
    rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.heads .real := by
  refine ⟨by simp [rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain, rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals] at ⊢
  slope_values [rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hc, rfl⟩ := hc
  have hQ : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hc
  obtain ⟨hD, hV⟩ := real_power_product (E := E) hF.1.1.2 hF.1.2
  rw [hQ]
  refine ⟨⟨⟨hF.1.1.1, hD⟩, hF.2⟩, ?_⟩
  rw [hV]
  ring

/-- The split order can be any defined value on a positive source chart. -/
def rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit : CalculusRule := { rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting with
  id := "integration.rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.6 P(x) (a+b x)^m (c+d x)^n (e+f x)^p:2"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "m") (.var "n"),
    .defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.heads : List HeadSemantics := []

theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit_holds_real :
    rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.HoldsForAllExponentsWithHeads rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.heads .real := by
  refine ⟨by simp [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  refine ⟨1, Filter.Eventually.of_forall fun x hF => ?_⟩
  simp only [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit, rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals] at ⊢
  slope_values [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting] at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, evalWithPowers] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hc, rfl, hK, hk⟩ := hc
  have hQ : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hc
  have h1 := hF.1.1.2
  have h2 := hF.1.2
  obtain ⟨hD, hV⟩ := real_power_product (E := E) h1 h2
  have hk' : (∃ j : ℤ, E.fn "k" [m] = j) ∨ ¬∃ j : ℤ, m = j := hk.imp And.right (fun h ⟨j, hj⟩ => h j hj)
  have h1' := shifted_real_power (E := E) h1 hk'
  have h2' := shifted_real_power (E := E) h2 hk'
  obtain ⟨hD', hV'⟩ := real_power_product (E := E) h1' h2'
  have hz := rpow_ne_zero_of_defined hD'
  rw [hQ]
  refine ⟨⟨⟨hF.1.1.1, hD⟩, hF.2⟩, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hK | exact h1' | exact h2' | exact hD' | exact hz
  · exact (congrArg (fun q => q * _) hV'.symm).trans (mul_inv_cancel₀ hz)
  · rw [hV]
    ring

theorem rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1,
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "b" ∨ k = "d" then 2 else if k = "m" ∨ k = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain.body := by
  norm_num [rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewritingOnRealSourceDomain, rubi01_01_01_06Rule001PolynomialTimesThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1,
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "b" ∨ k = "d" then 2 else if k = "m" ∨ k = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit.body := by
  norm_num [rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewritingWithDefinedRealSplit, rubi01_01_01_06Rule002PolynomialTimesThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  right
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
  omega

end OSR.Rubi

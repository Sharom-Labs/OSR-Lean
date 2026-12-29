module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerIdentities

@[expose] public noncomputable section

/-! # Factor affine and quadratic powers without routing selectors -/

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

/-- The split order can be any defined value on a positive source chart. -/
def rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit : CalculusRule := { rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:92"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.var "c") (.var "f"))) (.int 0),
    .eq (.var "m") (.var "n"),
    .defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit_holds_real :
    rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.heads .real := by
  refine ⟨by simp [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  refine ⟨1, Filter.Eventually.of_forall fun x hF => ?_⟩
  simp only [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals] at ⊢
  slope_values [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, evalWithPowers] at hc
  generalize env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨hc, rfl, hK, hk⟩ := hc
  have hQ : c * e + d * f * x ^ 2 = (c + d * x) * (e + f * x) := by linear_combination -x * hc
  have h1 := hF.1.1
  have h2 := hF.1.2
  obtain ⟨hD, hV⟩ := real_power_product (E := E) h1 h2
  have hk' : (∃ j : ℤ, E.fn "k" [m] = j) ∨ ¬∃ j : ℤ, m = j := hk.imp And.right (fun h ⟨j, hj⟩ => h j hj)
  have h1' := shifted_real_power (E := E) h1 hk'
  have h2' := shifted_real_power (E := E) h2 hk'
  obtain ⟨hD', hV'⟩ := real_power_product (E := E) h1' h2'
  have hz := rpow_ne_zero_of_defined hD'
  rw [hQ]
  refine ⟨⟨hD, hF.2⟩, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hK | exact h1' | exact h2' | exact hD' | exact hz
  · exact (congrArg (fun q => q * _) hV'.symm).trans (mul_inv_cancel₀ hz)
  · rw [hV]
    ring

theorem rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1,
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "b" then 0 else if k = "c" then -1 else if k = "d" ∨ k = "f" then 2 else if k = "m" ∨ k = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit.body := by
  norm_num [rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewritingWithDefinedRealSplit, rubi01_01_02_09Rule010TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  right
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
  omega

/-- Integer quadratic powers factor with no restriction on the other orders. -/
def rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder : CalculusRule := { rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.var "p"), .ne (.var "c") (.int 0), .ne (.var "d") (.int 0)] }

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) [PowerOfConjugatesLaw I P] :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.conditions rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.body rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.result rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder, rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "e" = e, env "f" = f, env "n" = n,
      env "a" = a, env "b" = b, env "p" = p at *
  obtain ⟨hq1, hp, H1, H2⟩ := hc
  have hn1 : d ^ 2 ≠ 0 := by
    rw [show d ^ 2 = d ^ 2 by ring]
    exact pow_ne_zero _ H2
  obtain rfl : a = -(b * c ^ 2) / d ^ 2 := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨⟨H10, H11⟩, H12⟩ := hF
  have hs_1 : -(b * c ^ 2) / d ^ 2 + b * x ^ 2 = (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x)
      * (c + d * x) := by field_simp; ring
  have hj1 := L.conj (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) (c + d * x) (-(b
      * c) / d ^ 2) c p (.inl hp) (by field_simp; ring)
  have hj1d := hj1.1.1 (by rw [← hs_1]; exact H12)
  have hp1 : P.powDefined (-(b * c ^ 2) / d ^ 2 + b * x ^ 2) p ∧ P.pow (-(b * c ^ 2) / d ^ 2 + b
      * x ^ 2) p = P.pow (-(b * c ^ 2) / d ^ 2 * c⁻¹ + b * d⁻¹ * x) p * P.pow (c + d * x) p :=
      ⟨H12, by rw [hs_1, hj1.2 (by rw [← hs_1]; exact H12)]⟩
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := c + d * x) (e := m + p) (r := P.pow (c + d * x) m * P.pow (c + d
      * x) p) 1 1 0 H10 hj1d.2
      rfl (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨hp2.1, H11⟩, ⟨H1, H2⟩, hj1d.1⟩, ?_⟩
  ring

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_holds_real : rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.HoldsForAllExponents .real := rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_holds_complex : rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_holds_of_laws InterpretationLawsNearPoint.complex

end

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_instance_real :
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "m" ∨ k = "n" then 0 else 1
    (∀ c ∈ rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.body := by
  norm_num [rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder, rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder_instance_complex :
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun k => if k = "a" then -1 else if k = "m" ∨ k = "n" then 0 else 1
    (∀ c ∈ rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 2) rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder.body := by
  norm_num [rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtIntegralQuadraticOrder, rubi01_01_02_09Rule001TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi

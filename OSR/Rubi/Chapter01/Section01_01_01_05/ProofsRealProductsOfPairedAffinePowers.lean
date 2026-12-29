module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_01_05.StatedRules001To007AndUnreleasedRules006To008AndVersion4_16Rules004To005
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.QuadraticRootQuotient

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
def rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain : CalculusRule := { rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n:1"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "m") (.var "n")] }

noncomputable def rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.heads : List HeadSemantics := []

theorem rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain_holds_real :
    rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.heads .real := by
  refine ⟨by simp [rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain, rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals] at ⊢
  slope_values [rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hc, rfl⟩ := hc
  have hQ : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hc
  obtain ⟨hD, hV⟩ := real_power_product (E := E) hF.1.2 hF.2
  rw [hQ]
  refine ⟨⟨hF.1.1, hD⟩, ?_⟩
  rw [hV]
  ring

/-- The split order can be any defined value on a positive source chart. -/
def rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit : CalculusRule := { rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting with
  id := "integration.rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n:2"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .eq (.var "m") (.var "n"),
    .defined (.fn "k" (.args [(.var "m")])),
    .or (.int (.fn "k" (.args [(.var "m")]))) (.nint (.var "m"))] }

noncomputable def rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.heads : List HeadSemantics := []

theorem rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit_holds_real :
    rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.heads .real := by
  refine ⟨by simp [rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  refine ⟨1, Filter.Eventually.of_forall fun x hF => ?_⟩
  simp only [rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit, rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals] at ⊢
  slope_values [rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting] at hc hF ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, evalWithPowers] at hc
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  obtain ⟨hc, rfl, hK, hk⟩ := hc
  have hQ : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by linear_combination -x * hc
  have h1 := hF.1.2
  have h2 := hF.2
  obtain ⟨hD, hV⟩ := real_power_product (E := E) h1 h2
  have hk' : (∃ j : ℤ, E.fn "k" [m] = j) ∨ ¬∃ j : ℤ, m = j := hk.imp And.right (fun h ⟨j, hj⟩ => h j hj)
  have h1' := shifted_real_power (E := E) h1 hk'
  have h2' := shifted_real_power (E := E) h2 hk'
  obtain ⟨hD', hV'⟩ := real_power_product (E := E) h1' h2'
  have hz := rpow_ne_zero_of_defined hD'
  rw [hQ]
  refine ⟨⟨hF.1.1, hD⟩, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | exact hK | exact h1' | exact h2' | exact hD' | exact hz
  · exact (congrArg (fun q => q * _) hV'.symm).trans (mul_inv_cancel₀ hz)
  · rw [hV]
    ring

theorem rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1,
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "b" ∨ k = "d" then 2 else if k = "m" ∨ k = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain.body := by
  norm_num [rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewritingOnRealSourceDomain, rubi01_01_01_05Rule001PolynomialTimesTwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]

theorem rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun h _ => if h = "k" then 1/3 else 1,
      fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "a" then -1 else if k = "b" ∨ k = "d" then 2 else if k = "m" ∨ k = "n" then 1/2 else 1
    (∀ c ∈ rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit.body := by
  norm_num [rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewritingWithDefinedRealSplit, rubi01_01_01_05Rule002PolynomialTimesTwoLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff]
  right
  intro j hj
  have h : (2 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (2 : ℤ) * j = 1 := by exact_mod_cast h
  omega

/-- Shift by a half when the source power forces the square root domain. -/
def rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder : CalculusRule := { rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting with
  id := "integration.rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.5 P(x) (a+b x)^m (c+d x)^n.m:4"
  conditions := [.nint (.var "n")] }

noncomputable def rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.heads : List HeadSemantics := []

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P)
    (hroot : ∀ {q n : 𝕜}, (¬∃ k : ℤ, n = (k : 𝕜)) → P.powDefined q n → I.rootDefined q 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.conditions rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.body rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.result rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_true, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨⟨hPx, hpow⟩, hdenom⟩ := hF
  have hr := hroot hc hpow
  obtain ⟨hs, he, hz⟩ := L.pow_add_half hpow hr
  refine ⟨⟨⟨hr, hz⟩, ⟨hPx, hs⟩, hdenom⟩, ?_⟩
  rw [he]
  field_simp

end

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_holds_real :
    rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.heads], fun E _ => ?_⟩
  exact rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_holds_of_laws (InterpretationLaws.realWithHeads E) fun hn hp =>
    real_root_defined_of_power hn hp

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_instance_real :
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun k => if k = "n" then 1/3 else if k = "b" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.body := by
  norm_num [rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  intro j hj
  have h : (3 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (3 : ℤ) * j = 1 := by exact_mod_cast h
  omega

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_holds_complex :
    rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.HoldsForAllExponentsWithHeads rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.heads .complex := by
  refine .of_off_all_cuts (by decide) ?_
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.heads], fun E _ => ?_⟩
  exact rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_holds_of_laws (InterpretationLaws.complexWithHeads E) fun hn hp =>
    ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl (hp.resolve_right fun h => hn h.2)⟩

theorem rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun k => if k = "n" then 1/3 else if k = "b" ∨ k = "d" then 0 else 1
    (∀ c ∈ rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder.body := by
  norm_num [rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewritingAtNonintegerOrder, rubi01_01_01_05Rule004PolynomialTimesLinearPowerOverLinearRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]
  intro j hj
  have hj := congrArg Complex.re hj
  norm_num [Complex.div_re] at hj
  have h : (3 : ℝ) * (j : ℝ) = 1 := by linarith
  have h' : (3 : ℤ) * j = 1 := by exact_mod_cast h
  omega

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.TrigReduction

@[expose] public noncomputable section

/-! # A weighted sine-root recurrence with its written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Nonzero factors of the written denominators, with no order or weight selector. -/
def rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction with
    id := "integration.rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors"
    legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.3.1 (a+b sin)^m (c+d sin)^n (A+B sin):15"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
      .ne (.var "f") (.int 0), .ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0)] }

noncomputable def rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.heads : List HeadSemantics := []

private theorem sine_root_slope_ne [CharZero 𝕜] (L : InterpretationLaws I P) {env : String → 𝕜}
    (hc : ∀ c ∈ rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions, ConditionHoldsWithPowers I P env c) : env "b" ≠ 0 := by
  have hab := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
  have hdiv := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.2
  simp [evalWithPowers, L.pow.pow_two] at hab hdiv
  intro hb
  simp [hb, mul_self_eq_zero] at hab
  exact hdiv (by simp [hb, hab])

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.body)
      rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.result rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨hq1, H5, H6, hn1, hdiv⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => hdiv (by linear_combination h)
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : d * f * (n + 1) * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := by
    rw [show d * f * (n + 1) * (b * c + a * d) * I.root (a + b * I.sin (e + f * x)) 2 =
        (n + 1) * d * f * I.root (a + b * I.sin (e + f * x)) 2 * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H6)) (H5)) ((L.root_ne_zero H9 H8)))
        (hv1)
  have hn3 : 2 * d * (n + 1) * (b * c + a * d) ≠ 0 := by
    rw [show 2 * d * (n + 1) * (b * c + a * d) = 2 * (n + 1) * d * (a * d + b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H6)) (hv1)
  refine ⟨⟨H9, hp1.1⟩, ⟨⟨⟨hp1.1, H9, hn2⟩, hn3⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) n * b ^ 2 * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin
      (e + f * x)))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) * (a + b * I.sin
      (e + f * x)) * (a * d + b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c - 2 * b * d * n * I.sin (e + f * x) - 3 * b * d * I.sin
      (e + f * x))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) *
      (a * d + b * c))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((P.pow (c + d * I.sin (e + f * x)) n * (-(A * d) + B * c) *
      (2 * a * d * n + 2 * a * d - b * c + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin
      (e + f * x))) / (2 * d * I.root (a + b * I.sin (e + f * x)) 2 * (n + 1) * (a + b * I.sin
      (e + f * x)) * (a * d + b * c))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H8)
  have hn4 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn5 : b * c + a * d ≠ 0 := fun h => hv1 (by linear_combination h)
  rw [show a * d + b * c = b * c + a * d by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) n = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : n + 1 = D1 at *
  generalize eD2 : b * c + a * d = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.heads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun env hc => ⟨sine_root_slope_ne (InterpretationLaws.realWithHeads E) hc,
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.heads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun env hc => ⟨sine_root_slope_ne (InterpretationLaws.complexWithHeads E) hc,
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))⟩,
    ((rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_holds_of_laws (InterpretationLaws.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

/-- Both binomials have equal squares of their coefficients; the linear weight is constant. -/
def weightedSineRootSample {𝕜 : Type} [Zero 𝕜] [One 𝕜] (s : String) : 𝕜 :=
  if s = "B" || s = "e" || s = "n" then 0 else 1

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_instance_real :
    let r := rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors
    let env : String → ℝ := weightedSineRootSample
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have L := InterpretationLaws.real
  norm_num [rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction, weightedSineRootSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow.pow_two,
    L.pow.pow_neg_one, FieldInterpretation.real, PowerExtension.real, intValue_real_two]

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors_instance_complex :
    let r := rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors
    let env : String → ℂ := weightedSineRootSample
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have L := InterpretationLaws.complex
  norm_num [rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReductionWithWrittenDivisors, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction, weightedSineRootSample,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow.pow_two,
    L.pow.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex, intValue_complex_two]

end OSR.Rubi

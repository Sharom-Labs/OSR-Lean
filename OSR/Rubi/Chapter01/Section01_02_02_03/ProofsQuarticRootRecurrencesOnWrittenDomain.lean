module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules088To114OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Quartic-root recurrences away from the zeros of the written radical -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology Polynomial
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem eventually_quartic_ne_zero (a b c t : 𝕜) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∀ᶠ x in 𝓝[≠] t, a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by
  classical
  let p : Polynomial 𝕜 := C a + C b * X ^ 2 + C c * X ^ 4
  have hp : p ≠ 0 := by
    intro hz
    apply h.elim (fun ha => ha ?_) (fun hb => hb.elim (fun hn => hn ?_) (fun hn => hn ?_))
    · simpa [p, coeff_add, coeff_C_mul, coeff_X_pow] using congrArg (fun r : Polynomial 𝕜 => r.coeff 0) hz
    · simpa [p, coeff_add, coeff_C_mul, coeff_X_pow] using congrArg (fun r : Polynomial 𝕜 => r.coeff 2) hz
    · simpa [p, coeff_add, coeff_C_mul, coeff_X_pow] using congrArg (fun r : Polynomial 𝕜 => r.coeff 4) hz
  have hs : ∀ᶠ x in 𝓝[≠] t, ∀ y ∈ p.roots.toFinset, x ≠ y := (Finset.eventually_all _).2 fun y _ => by
    by_cases hy : t = y
    · subst y
      exact self_mem_nhdsWithin
    · exact eventually_ne_nhdsWithin hy
  filter_upwards [hs] with x hx hn
  exact hx x (by simpa [hp, p, IsRoot.def] using hn) rfl

/-- Exclude only the zeros of the written radical and of the scalar denominator. -/
def rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain : CalculusRule := { rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction with
  id := "integration.rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:97"
  excluded := [(.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "q") (.int (-1)),
    .or (.ne (.var "a") (.int 0)) (.or (.ne (.var "b") (.int 0)) (.ne (.var "c") (.int 0)))] }

noncomputable def rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.conditions rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.body rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.excluded := by
  refine L.excluded_point_isolated fun env hc x _ => ?_
  simp [rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Function.update_of_ne] at hc ⊢
  exact eventually_quartic_ne_zero (env "a") (env "b") (env "c") x hc.2.2

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.conditions (undefinedAtZerosOf rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.body rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.excluded) rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.result rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain, rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReduction, undefinedAtZerosOf, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hd, hq, _⟩ := hc
  obtain ⟨⟨H8, H9⟩, hR⟩ := hF
  have hp4 : P.pow x 4 = x ^ 4 := by exact_mod_cast L.pow.pow_int x 4
  have hn4 : a + b * x ^ 2 + c * x ^ 4 ≠ 0 := by simpa only [L.pow.pow_two, hp4] using hR.2
  have hq1 : 1 + q ≠ 0 := fun h => hq (by linear_combination h)
  have hp2 := L.pow.defined_add_int 1 H8
  simp only [Int.cast_one] at hp2
  rw [show q + 1 + -1 = q by ring, L.pow_add_one (L.pow.ne_zero _ _ H8)]
  have hn7 : 2 * d * (q + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd) fun h => hq (by linear_combination h)
  refine ⟨⟨hp2, H9, (L.root_ne_zero H9 hn4)⟩, ⟨⟨⟨⟨hp2, H9⟩, hn7⟩, hn7⟩, fun _ => hn4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2 + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H9 hn4)
  have hs1 := L.root_sq _ H9
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + b * x ^ 2 + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) - c * x ^ 4 + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(b * x ^ 2) - c * x ^ 4 + X2 ^ 2) + b * x ^ 2 + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring_nf
  field_simp
  ring

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.heads rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.heads],
    fun E _ => ⟨rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.heads rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain.heads],
    fun E _ => ⟨rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi01_02_02_03Rule097QuadraticBinomialPowerTimesSqrtQuarticTrinomialReductionWithWrittenRadicalDomain_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

/-- Exclude only the zeros of the written radical and of the scalar denominator. -/
def rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain : CalculusRule := { rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction with
  id := "integration.rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p.m:98"
  excluded := [(.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))]
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "q") (.int (-1)),
    .or (.ne (.var "a") (.int 0)) (.ne (.var "c") (.int 0))] }

noncomputable def rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.heads : List HeadSemantics := []

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_excluded_points_isolated [CharZero 𝕜] (L : InterpretationLaws I P) :
    ExcludedPointsAreIsolatedForAllExponents I P "x" rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.conditions rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.body rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.excluded := by
  refine L.excluded_point_isolated fun env hc x _ => ?_
  simp [rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Function.update_of_ne] at hc ⊢
  simpa using eventually_quartic_ne_zero (env "a") 0 (env "c") x ((hc.2.2).imp_right Or.inr)

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.conditions (undefinedAtZerosOf rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.body rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.excluded) rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.result rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain, rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReduction, undefinedAtZerosOf, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c at *
  obtain ⟨hd, hq, _⟩ := hc
  obtain ⟨⟨H6, H7⟩, hR⟩ := hF
  have hp4 : P.pow x 4 = x ^ 4 := by exact_mod_cast L.pow.pow_int x 4
  have hn3 : a + c * x ^ 4 ≠ 0 := by simpa only [L.pow.pow_two, hp4] using hR.2
  have hq1 : 1 + q ≠ 0 := fun h => hq (by linear_combination h)
  have hp2 := L.pow.defined_add_int 1 H6
  simp only [Int.cast_one] at hp2
  rw [show q + 1 + -1 = q by ring, L.pow_add_one (L.pow.ne_zero _ _ H6)]
  have hn6 : 2 * d * (q + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hd) fun h => hq (by linear_combination h)
  refine ⟨⟨hp2, H7, (L.root_ne_zero H7 hn3)⟩, ⟨⟨⟨⟨hp2, H7⟩, hn6⟩, hn6⟩, fun _ => hn3⟩, ?_⟩
  have hx1 : I.root (a + c * x ^ 4) 2 ≠ 0 := (L.root_ne_zero H7 hn3)
  have hs1 := L.root_sq _ H7
  generalize P.pow (d + e * x ^ 2) q = X1 at *
  generalize I.root (a + c * x ^ 4) 2 = X2 at *
  obtain rfl : a = -(c * x ^ 4) + X2 ^ 2 := by linear_combination -hs1
  generalize eD1 : (-(c * x ^ 4) + X2 ^ 2) + c * x ^ 4 = D1 at *
  generalize eD2 : q + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring_nf
  field_simp
  ring

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.heads rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.heads],
    fun E _ => ⟨rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_excluded_points_isolated (InterpretationLaws.realWithHeads E),
      rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_holds_of_laws (InterpretationLaws.realWithHeads E)⟩⟩

theorem rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.heads rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain.heads],
    fun E _ => ⟨rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_excluded_points_isolated (InterpretationLaws.complexWithHeads E),
      rubi01_02_02_03Rule098QuadraticBinomialPowerTimesSqrtQuarticBinomialReductionWithWrittenRadicalDomain_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩⟩

end OSR.Rubi

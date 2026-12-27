module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules002To013WithPowersOfLinearInSin
public import OSR.Rubi.Chapter04.Section04_01_03_01.StatedRules014To025WithPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TwoIntegralExpansion

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.3.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section04_01_03_01.sqrt_quotients_with_numerator_identity (a b c d s A B : ℝ)
    (g0 : ¬b * c + -(a * d) = 0)
    (g1 : a ^ 2 + -b ^ 2 = 0)
    (_g2 : ¬c ^ 2 + -d ^ 2 = 0)
    (hw : (0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0)
    : ¬b = 0 ∧ ((0 ≤ a + b * s ∧ 0 ≤ c + d * s) ∧ ¬√(a + b * s) = 0 ∧ ¬√(c + d * s) = 0) ∧ (0 ≤ a + b * s ∧ 0 ≤ c + d * s ∧ ¬√(c + d * s) = 0) ∧ (A + B * s) * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) = (A * b + -(a * B)) * (b)⁻¹ * ((√(c + d * s))⁻¹ * (√(a + b * s))⁻¹) + B * (b)⁻¹ * (√(a + b * s) * (√(c + d * s))⁻¹) := by
  casesm* _ ∧ _
  have hu := Real.sq_sqrt (show 0 ≤ a + b * s by assumption)
  generalize √(a + b * s) = u at *
  have hv := Real.sq_sqrt (show 0 ≤ c + d * s by assumption)
  generalize √(c + d * s) = v at *
  have hb : b ≠ 0 := by intro h; subst b; simp_all
  (repeat' apply And.intro) <;> first | assumption | (field_simp [*]; grobner)

theorem rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion_holds_real_integer_exponents : rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.Holds .real := by
  apply Toolkit.two_integral_expansion_holds_of_pointwise_eq rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.body (rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals[0]!).2 (rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.integrals[1]!).2 (Toolkit.leftFactorOfFirstSummand rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result) (Toolkit.leftFactorOfSecondSummand rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.result) (by decide) (by decide)
  intro env guards w hw
  have g0 := guards _ (show rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions[0]! ∈ rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion])
  have g1 := guards _ (show rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions[1]! ∈ rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion])
  have g2 := guards _ (show rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions[2]! ∈ rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion.conditions by simp [rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion])
  norm_num [rubi04_01_03_01Rule017LinearInSinOverTwoSqrtsOfLinearInSinExpansion, Toolkit.leftFactorOfFirstSummand, Toolkit.leftFactorOfSecondSummand, Condition.Holds, Defined, eval, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, Real.cot_eq_cos_div_sin] at g0 g1 g2 hw ⊢
  exact Section04_01_03_01.sqrt_quotients_with_numerator_identity _ _ _ _ _ _ _ g0 g1 g2 hw

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.conditions rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.body rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.result rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n, env "A" = A, env "B" = B at *
  obtain ⟨H1, hq1, H2, Ho1, -, ⟨k1, hi1⟩, -, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : m = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H10, H11⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.sin
      (e + f * x)) n * (c + d * I.sin (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := c + d * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.sin
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a + b * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a + b * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn1 : (k1 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : a * f * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * f * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) = (-1) *
        ((k1 : 𝕜) + 1) * a * f * (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (H5)) (hn2)
  have hn4 : a * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) ≠ 0 := by
    rw [show a * (2 * ((k1 : 𝕜) / 2) + 1) * (b * c + -1 * a * d) = (-1) * ((k1 : 𝕜) + 1) * a *
        (a * d - b * c) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (H3)) (hn2)
  refine ⟨⟨hp4.1, H11⟩, ⟨⟨⟨H10, hp1.1⟩, hn3⟩, hn4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * b * (-(A * b) + B * a) * (2 * a * d * n + 2 * a * d + b * c *
      (k1 : 𝕜) + 2 * b * d * n * I.sin (e + f * x) + b * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * b * d * I.sin (e + f * x))) / (2 * a * ((k1 : 𝕜) + 1) * (a + b * I.sin
      (e + f * x)) * (a * d - b * c))) (L.fn.cos_sq_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * P.pow (c + d * I.sin
      (e + f * x)) n * ((-1) * 2 * A * a * d * n - 2 * A * a * d - A * b * c *
      (k1 : 𝕜) - 2 * A * b * d * n * I.sin (e + f * x) - A * b * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * A * b * d * I.sin (e + f * x) + B * a * c *
      (k1 : 𝕜) - 2 * B * a * d * n * I.sin (e + f * x) + B * a * d * I.sin (e + f * x) *
      (k1 : 𝕜) - 2 * B * a * d * I.sin (e + f * x) - 2 * B * b * d * n * I.sin
      (e + f * x) ^ 2 - 2 * B * b * d * I.sin (e + f * x) ^ 2))) / (2 * a * ((k1 : 𝕜) + 1) *
      (a + b * I.sin (e + f * x)) * (a * d - b * c))) hq1 ?_
  have hx1 : a + b * I.sin (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : 2 * ((k1 : 𝕜) / 2) + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  rw [show (k1 : 𝕜) + 1 = 2 * ((k1 : 𝕜) / 2) + 1 by ring]
  rw [show a * d - b * c = -1 * (b * c + -1 * a * d) by ring]
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 2 * ((k1 : 𝕜) / 2) + 1 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_real : rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .real := rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_complex : rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_03_01Rule013TwoPowersOfLinearInSinTimesLinearInSinReduction_holds_of_laws InterpretationLaws.complex .complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.body)
      rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.result rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  obtain ⟨H1, hq1, H2, Ho1, H3, H4, H5, H6, H7⟩ := hc
  have hv1 : a * d + b * c ≠ 0 := fun h => (mul_ne_zero H2 (pow_ne_zero 2 H4))
      (by linear_combination (-1) * ((a * d - b * c) * h + (-d ^ 2) * hq1))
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
  have hn1 : n + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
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

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.heads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.heads rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))⟩,
    ((rubi04_01_03_01Rule015SqrtOfLinearInSinTimesPowerOfLinearInSinTimesLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi

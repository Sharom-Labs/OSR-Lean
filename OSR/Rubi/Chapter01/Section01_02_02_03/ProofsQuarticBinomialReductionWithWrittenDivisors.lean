module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules001To027OfQuadraticBinomialPowerTimesOrOverQuartic
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules028To063OfQuadraticBinomialTimesOrOverSqrtQuartic
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # A quartic reduction with only its written divisors

The shifted quartic contributes the nonzero chart at `x`;
the polynomial multiplying the residual integral may vanish.
-/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction with
    id := "integration.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:3"
    conditions := [.ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The reduction with only the nonzero factors of its written denominator. -/
def rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction with
    id := "integration.rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:21"
    conditions := [.ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 1)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.int 4) (.var "p")) (.int 3)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.conditions OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.result OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm, rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H6⟩ := hc
  have hp1 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p * (b * x ^ 2 + c * x ^ 4)) 1 1 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := b * x ^ 2 + c * x ^ 4) (e := p + 1 + -1) (r := P.pow (b * x ^ 2 + c
      * x ^ 4) p) 1 0 hF rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF)
      (by linear_combination (x * (b + c * x ^ 2)) * h)
  have hn2 : c * (4 * p + 3) * x ≠ 0 := by
    rw [show c * (4 * p + 3) * x = c * x * (4 * p + 3) by ring]
    exact mul_ne_zero (mul_ne_zero (H6) (hn1)) (H1)
  refine ⟨hF, ⟨⟨hp1.1, hn2⟩, mul_ne_zero (H6) (H1)⟩, ?_⟩
  generalize P.pow (b * x ^ 2 + c * x ^ 4) p = X1 at *
  generalize eD1 : 4 * p + 3 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body
        rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.result
      rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  have hba := hF
  obtain ⟨hn3, hn4, hn5⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hba.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hd1 h1 hp1
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize hz1 : a + b * t ^ 2 + c * t ^ 4 = z1 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  generalize hw3 : 4 * p + 1 = w3 at *
  generalize hw4 : 4 * p + 3 = w4 at *
  field_simp
  subst hw1 hw2 hw3 hw4 hz1
  grind

theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real
  :=
  rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

private theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsOffAllCuts
  .complex :=
  rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction.conditions := by
  norm_num [rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReductionWithWrittenDivisors, rubi01_02_02_03Rule003QuadraticBinomialTimesQuarticPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]
  exact ⟨0, by norm_num⟩

/-- A defined input outside the old selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReductionWithWrittenDivisors, rubi01_02_02_03Rule028QuadraticBinomialTimesQuarticTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq,
    List.cons_append, List.nil_append]

end OSR.Rubi

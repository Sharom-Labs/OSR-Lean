module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules044To076WithPowersOfLinearAndQuadratic
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Recurrence at a shared affine and quadratic root -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- At a shared root the resultant is zero. Use the recurrence obtained by differentiating
`(d + e x)^(m+1)/(a + b x + c x²)`, with the same source. -/
def rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot : CalculusRule :=
  {rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction with
    id := rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction.id ++ "AtSharedRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:49"
    result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "m") (.var "e")) (.int (-1))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "e") (.int (-1)))) (.pow (.app2 .mul (.var "m") (.var "e")) (.int (-1)))) (.var "I1")))
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0)] }

/-- The second release selector has the same source and the same shared-root recurrence. -/
def rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot : CalculusRule :=
  {rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot with
    id := rubi01_02_01_02Rule051LinearPowerOverQuadraticReduction.id ++ "AtSharedRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:51"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0)] }

private theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.conditions rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.body rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.result rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot, rubi01_02_01_02Rule049LinearPowerOverQuadraticReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hR, he, hm⟩ := hc
  obtain ⟨hL, hQ⟩ := hF
  have hp1 := L.shift (v := d + e * x) (e := m + 1) (r := P.pow (d + e * x) m * (d + e * x)) 1 1 hL rfl
      (by push_cast; ring) (by simp)
  have hp2 := L.shift (v := d + e * x) (e := m + 2) (r := P.pow (d + e * x) m * (d + e * x)^2) 1 2 hL rfl
      (by push_cast; ring) (by simp)
  have hp0 := L.shift (v := d + e * x) (e := m + 1 + -1) (r := P.pow (d + e * x) m) 1 0 hL rfl
      (by push_cast; ring) (by simp)
  have hme : m * e ≠ 0 := mul_ne_zero hm he
  simp only [hp1.1, hp1.2, hp2.1, hp2.2, hp0.2, hQ, hme, he, not_false_eq_true, true_and, and_true]
  generalize hT : a + b * x + c * x ^ 2 = T at hQ ⊢
  field_simp
  subst T
  linear_combination hR * P.pow (d + e * x) m


theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_real :
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_complex :
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot_holds_real :
    rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot.HoldsForAllExponents .real :=
  rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot_holds_complex :
    rubi01_02_01_02Rule051LinearPowerOverQuadraticReductionAtSharedRoot.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun δ h0 h1 =>
    rubi01_02_01_02Rule049LinearPowerOverQuadraticReductionAtSharedRoot_holds_of_laws (InterpretationLaws.turned_of_pos _ h0 h1)

/-- The original order selector excludes both order divisors, so the zero and nonzero
resultant branches together cover the full release range. -/
theorem shared_root_order_nonresonant_real {m : ℝ} (h : m < -1) : m ≠ 0 ∧ m + 1 ≠ 0 := by
  constructor <;> intro hz <;> linarith

/-- The same order implication for the complex interpretation of the release selector. -/
theorem shared_root_order_nonresonant_complex {m : ℂ}
    (h : FieldInterpretation.complex.lt m (-1)) : m ≠ 0 ∧ m + 1 ≠ 0 := by
  have hRe : m.re < -1 := by simpa using h.2.2
  obtain ⟨h0, h1⟩ := shared_root_order_nonresonant_real hRe
  exact ⟨fun hz => h0 (by simpa using congrArg Complex.re hz),
    fun hz => h1 (by simpa using congrArg Complex.re hz)⟩

end

end OSR.Rubi

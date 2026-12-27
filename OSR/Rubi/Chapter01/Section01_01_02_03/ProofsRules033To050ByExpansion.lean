module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.RealCounterexample
import OSR.FractionalPower.WithExt
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.BranchCutListedExpressions
import OSR.Toolkit.ComplexCubeRootPowers
import OSR.Toolkit.ComplexCubeRootQuadratic
import OSR.Toolkit.ComplexFourthRootQuadratic
import OSR.Toolkit.CubeRootConstants
import OSR.Toolkit.ExcludedPoints
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuarticPositive
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule
import OSR.Toolkit.RootQuadraticReadings
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #53: rewriting as the same integral. -/
theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_03Rule040TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.body rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.result rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat,
    pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hq1, H1, H2, H3, H4⟩ := hc
  obtain rfl : b = 2 * a * d / c := (eq_div_iff (H3)).2 (by linear_combination hq1)
  obtain ⟨H5, H6⟩ := hF
  replace H5 := H5.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 4 (by decide) (by norm_num))
  refine ⟨⟨⟨Or.inr H5, (L.pow_ne H5)⟩, Or.inr H5, H6⟩, ⟨H3, H3⟩, ?_⟩
  have hx1 : P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) ≠ 0 := (L.pow_ne H5)
  have hn1 : c + d * x ^ 2 ≠ 0 := fun h => H6 (by linear_combination P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) * h)
  have hn2 : c + d * x ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + 2 * a * d / c * x ^ 2) (3 * 4⁻¹) = X1 at *
  generalize eD1 : c + d * x ^ 2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.real

theorem rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule033OneOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialExpansion_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.body rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.result rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn1 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨⟨H5, H6⟩, hn1⟩, ⟨H5, H6⟩, hn1⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  field_simp
  ring

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule048SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.conditions rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.body rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.result rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hN ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨-, -, H1, H2, H3, H4⟩ := hc
  have hF := hN.self_of_nhds
  obtain ⟨H5, H6, H7⟩ := hF
  have hr1 : a + b * x ^ 2 ≠ 0 := L.base_ne_zero_of_eventually_pow_defined (a := a) (b := b) 1 (f := fun y => a + b * y ^ 2)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1 H2
  have hn2 : I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 ≠ 0 := by
    rw [show I.root (a + b * x ^ 2) 2 * I.root (c + d * x ^ 2) 2 = I.root (a + b * x ^ 2) 2
        * I.root (c + d * x ^ 2) 2 by ring]
    exact mul_ne_zero ((L.root_ne_zero H5 hr1)) (H7)
  refine ⟨⟨⟨H6, H5, (L.root_ne_zero H5 hr1)⟩, ⟨H5, H6⟩, hn2⟩, ⟨H4, H4⟩, ?_⟩
  have hx1 : I.root (a + b * x ^ 2) 2 ≠ 0 := (L.root_ne_zero H5 hr1)
  have hs1 := L.root_sq _ H5
  have hs2 := L.root_sq _ H6
  generalize I.root (a + b * x ^ 2) 2 = X1 at *
  generalize I.root (c + d * x ^ 2) 2 = X2 at *
  obtain rfl : a = -(b * x ^ 2) + X1 ^ 2 := by linear_combination -hs1
  obtain rfl : c = -(d * x ^ 2) + X2 ^ 2 := by linear_combination -hs2
  field_simp
  ring

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_real : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .real := rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.real

theorem rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_complex : rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion.HoldsForAllExponents .complex := rubi01_01_02_03Rule050SqrtQuadraticBinomialOverSqrtQuadraticBinomialExpansion_holds_of_laws InterpretationLawsNearPoint.complex

end

end OSR.Rubi

namespace OSR.Rubi

open OSR.Calculus OSR.Toolkit OSR.FractionalPower OSR.FractionalPower.RealRule Filter Topology

/-- Use a logarithm of an absolute value in place of the printed inverse hyperbolic tangent. -/
def rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm : CalculusRule := { rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.var "a")) (.var "d")) (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.app2 .add (.app1 .arctan (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x"))) (.pow (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.app2 .mul (.int (-1)) (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")))) (.int (-1)))))))))
  description := "Fourth-root antiderivative with a real logarithm of an absolute value" }

def rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = -1`, `b = d = 1`, `c = -2`, at `x = 2`. -/
theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.conditions rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.body rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAbsoluteValueForm, rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real]
  simp only [pr, p1, p3, p4, ar, ad, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqneg⟩, a0, b0, _, d0⟩ := hc
  have hqpos : 0 < -b ^ 2 * a⁻¹ := by simpa only [neg_mul] using neg_pos.2 hqneg
  simp only [neg_one_mul, one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = -b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]
    exact rpow_quarter hqpos
  generalize (-b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = -b ^ 2 := by
    rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 1) (Or.inl rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) (hJ : c + d * v ^ 2 ≠ 0) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    fourth_root_negative_constant_slopes (W := W) (x := v) a0 H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne']) (fun z => mul_ne_zero b0 hJ (by rw [factor v H.2.1, z, mul_zero]))
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ htJ
  refine ⟨_, _, (ht.2.1.const_mul (b * (2 * √2 * a * d * q)⁻¹)), ?_, ?_⟩
  · change (W t * (c + d * t ^ 2))⁻¹ =
      b * (2 * √2 * a * d * q)⁻¹ *
        (2 * √2 * q * a / (W t * (a + W t ^ 4)))
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := fun z => mul_ne_zero b0 htJ (by rw [factor t H.2.1, z, mul_zero])
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -hs
  · filter_upwards [hF'] with v ⟨hQ, hJ⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have hn := (slopes v hQ hJ).1
    have hd := right_ne_zero_of_mul hn
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (simp only [← sub_eq_add_neg];
         simpa only [W, neg_one_mul, ← sub_eq_add_neg, ne_eq, inv_eq_zero] using hd)
    · simp only [sub_eq_add_neg, neg_one_mul, W]

/-- Use partial fractions with positive quadratic logarithm arguments. Unlike the
printed angular quotients, this form is regular at `x = 0`. -/
def rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm : CalculusRule := { rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := "integration.rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm"
  result := (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1))))) (.var "a")) (.var "d")) (.int (-1)))) (.app2 .add (.app2 .mul (.pow (.app2 .mul (.int 2) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.int 1))) (.app1 .arctan (.app2 .add (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))) (.app2 .mul (.int (-1)) (.int 1)))))) (.app2 .mul (.pow (.app2 .mul (.int 4) (.app2 .root (.int 2) (.int 2))) (.int (-1))) (.app2 .add (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1))))))) (.app2 .mul (.int (-1)) (.app1 .ln (.app2 .add (.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))) (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.pow (.int 4) (.int (-1))))) (.int (-1)))))))))))))
  description := "Fourth-root antiderivative with positive logarithm arguments, including at zero" }

def rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads : List HeadSemantics := []

/-- Instance: `a = b = d = 1`, `c = 2`, at `x = 0`. -/
theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.conditions rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.body rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm.result
  have L := InterpretationLaws.realWithHeads E
  refine L.antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormRegularLogarithmicForm, rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at hc hF ⊢
  have pr : ∀ u p, (PowerExtension.realWithHeads E).pow u p = u ^ p := fun _ _ => rfl
  have p1 := fun u => (real_with_heads_pow_defined_quarters E u).1
  have p3 := fun u => (real_with_heads_pow_defined_quarters E u).2.1
  have p4 := fun u => (real_with_heads_pow_defined_quarters E u).2.2
  have ar : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctan u = Real.arctan u := fun _ => rfl
  have ad : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).arctanDefined u := fun _ => trivial
  have rootTwo (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root u 2 = √u := rfl
  have rootTwoDefined (u : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).rootDefined u 2 ↔ 0 ≤ u := real_root_defined_two u
  have lr : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).ln u = Real.log u := fun _ => rfl
  have ld : ∀ u, (FieldInterpretation.real.withHeadInterpretation E).lnDefined u ↔ 0 < u := fun _ => Iff.rfl
  simp only [pr, p1, p3, p4, ar, ad, lr, ld, realWithHeads_lt, rootTwo, rootTwoDefined, true_and, and_true] at hc hF ⊢
  obtain ⟨he, ⟨_, hqpos⟩, a0, b0, _, d0⟩ := hc
  have ha : 0 < a := inv_pos.mp (pos_of_mul_pos_right hqpos (sq_nonneg b))
  simp only [one_mul, neg_one_mul] at ⊢
  have qpos := Real.rpow_pos_of_pos hqpos (4⁻¹ : ℝ)
  have q4 : ((b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ)) ^ (4 : ℕ) = b ^ 2 * a⁻¹ := by
    rw [← Real.rpow_natCast]; exact rpow_quarter hqpos
  generalize (b ^ 2 * a⁻¹) ^ (4⁻¹ : ℝ) = q at *
  have hq : q ^ 4 * a = b ^ 2 := by rw [q4, mul_assoc, inv_mul_cancel₀ a0, mul_one]
  let W (v : ℝ) := (a + b * v ^ 2) ^ (4⁻¹ : ℝ)
  have hF' : ∀ᶠ v in 𝓝 t, 0 < a + b * v ^ 2 ∧ c + d * v ^ 2 ≠ 0 := hF.mono fun v h => by
    simp only [ne_eq, mul_eq_zero, not_or] at h
    refine ⟨?_, h.2.2⟩
    rcases h.1 with ⟨j, hj, -⟩ | hp
    · exact (quarter_not_int (k := 1) (Or.inl rfl) ⟨j, by simpa using hj⟩).elim
    · exact hp
  have factor (v : ℝ) (hw : W v ^ 4 = a + b * v ^ 2) : b * (c + d * v ^ 2) = d * (a + W v ^ 4) := by
    linear_combination he - d * hw
  have slopes (v : ℝ) (hQ : 0 < a + b * v ^ 2) :=
    let H := hasDerivAt_quadratic_fourth_root hQ
    quartic_positive_substitution_slopes (W := W) (x := v) ha H.1 hq H.2.1 H.2.2
      (by change 2 * W v ^ 3 * (b * v / (2 * W v ^ 3)) = _; field_simp [show W v ≠ 0 from H.1.ne'])
  obtain ⟨htQ, htJ⟩ := hF'.self_of_nhds
  have H := hasDerivAt_quadratic_fourth_root htQ
  have ht := slopes t htQ
  refine ⟨_, _, (ht.2.2.1.const_mul (b * (√2 * q * a * d)⁻¹)), ?_, ?_⟩
  · change (W t * (c + d * t ^ 2))⁻¹ = _
    have w0 : W t ≠ 0 := H.1.ne'
    have y0 : a + W t ^ 4 ≠ 0 := by have w : 0 < W t := H.1; positivity
    have hs := factor t H.2.1
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    generalize W t = w at hs w0 y0 ⊢
    generalize c + d * t ^ 2 = J at hs htJ ⊢
    generalize a + w ^ 4 = y at hs y0 ⊢
    field_simp [htJ, w0, y0, R0, qpos.ne']
    linear_combination -hs
  · filter_upwards [hF'] with v ⟨hQ, _⟩
    have hW : 0 < W v := Real.rpow_pos_of_pos hQ _
    have R0 : √(2 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    have H := slopes v hQ
    refine ⟨?_, ?_⟩
    · repeat' apply And.intro
      all_goals first | assumption | exact Or.inr hqpos | exact Or.inr hQ | positivity |
        (first | exact H.1 | simpa only [W, neg_one_mul, ← sub_eq_add_neg] using H.2.1)
    · simp only [sub_eq_add_neg, neg_one_mul, one_mul, W]


end OSR.Rubi

namespace OSR.Rubi

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open OSR.Calculus OSR.Toolkit OSR.FractionalPower Filter Topology

/-- Keep the printed expression, ask for a value of `a^(1/3)`, and leave out the cuts of the inverse tangents. -/
def rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.defined (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.pow (.app2 .add (.pow (.var "a") (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.app2 .mul (.pow (.int 2) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int (-1)))) (.int 2)))]
  description := "Cube-root antiderivative with c = -3 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, -, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  obtain ⟨k0, hne, v1, v2, v3, v4⟩ := principal_cube_root_quadratic_minus_three_varies (δ := 1) (k := ComplexFunctions.sqrt (-1 * env "b" * (env "a")⁻¹))
    (t := t) (by norm_num) (by rw [complex_sqrt_sq]; field_simp) ha b0 (hF.mono fun v hv => hv.1)
  have A0 : env "a" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  rcases he with rfl | rfl | rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v1⟩
    filter_upwards [hne] with v hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, k0, hv.1, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v2⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A0, hu.1, hv.1, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v3⟩
    filter_upwards [hne] with v hv
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, not_false_eq_true, true_or, true_and]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v4⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, hu.1, hv.2, not_false_eq_true, true_or, true_and]

theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have k2 := complex_sqrt_sq (-1 * env "b" * (env "a")⁻¹)
  generalize ComplexFunctions.sqrt (-1 * env "b" * (env "a")⁻¹) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have B0 : (2 : ℂ) ^ (2 * 3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl two_ne_zero)
  have r0 := complex_sqrt_three_ne_zero
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  have six0 : (6 : ℂ) ≠ 0 := by norm_num
  simp only [hm, ha, a0, A0, B0, d0, r0, two0, six0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with v ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨h1, h2⟩, fd _ h3⟩, h4, fd _ h5⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hC.self_of_nhds
    obtain ⟨hu, hJ⟩ := hF.self_of_nhds
    have D := hasDerivAt_principal_cube_root_quadratic_minus_three (δ := 1) hasDerivAt_complex_arctan_one_add_one_mul_sq hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by norm_num) (by rw [k2]; field_simp)
      ha b0 d0 hc hu (right_ne_zero_of_mul hJ) (not_or.1 h1.1).2 h4.2 (by simpa using h1.2) (by simpa [← sub_eq_add_neg] using h2.2) (by simpa using h3)
      (by simpa using h5)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]
    try ring

/-- 1.1.2.3 #26 fails over ℝ at `a = d = 1`, `b = -1`, `c = 3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "b" then -1 else if s = "c" then 3 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p3, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (-1) (show (3 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- 1.1.2.3 #26 fails over ℂ at `a = d = 1`, `b = -1`, `c = 3`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "b" then -1 else if s = "c" then 3 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (-1) (show (3 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

theorem rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "b" then -1 else if s = "c" then 3 else 1) (by constants_off_cuts [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (-1) (show (3 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule026OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- Keep the printed expression, ask for a value of `a^(1/3)`, and leave out the cuts of the inverse tangents. -/
def rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.defined (.pow (.var "a") (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.pow (.int 3) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.pow (.app2 .mul (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .root (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2)))]
  description := "Cube-root antiderivative with c = 9 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, -, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  obtain ⟨k0, hne, v1, v2, v3⟩ := principal_cube_root_quadratic_nine_varies (ε := 1) (k := ComplexFunctions.sqrt (env "b" * (env "a")⁻¹))
    (t := t) (by norm_num) (by rw [complex_sqrt_sq]; field_simp) ha b0 (hF.mono fun v hv => hv.1)
  have A0 : env "a" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have A2 := pow_ne_zero 2 A0
  have three0 : (3 : ℂ) ≠ 0 := three_ne_zero
  rcases he with rfl | rfl | rfl
  · refine ⟨.of_forall fun v => ?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v1⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, not_false_eq_true, true_or, true_and]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v2⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A2, three0, hu.1, hv, not_false_eq_true, true_or, true_and, and_true, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v3⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A0, hu.1, hv, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have k2 := complex_sqrt_sq (env "b" * (env "a")⁻¹)
  generalize ComplexFunctions.sqrt (env "b" * (env "a")⁻¹) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have A2 := pow_ne_zero 2 A0
  have r0 := complex_sqrt_three_ne_zero
  have three0 : (3 : ℂ) ≠ 0 := three_ne_zero
  have four0 : (4 : ℂ) ≠ 0 := by norm_num
  have twelve0 : (12 : ℂ) ≠ 0 := by norm_num
  simp only [hm, ha, a0, A0, A2, d0, r0, three0, four0, twelve0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with v ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3.1, fd _ h3.2⟩
  · obtain ⟨h1, h2, h3⟩ := hC.self_of_nhds
    obtain ⟨hu, hJ⟩ := hF.self_of_nhds
    have D := hasDerivAt_principal_cube_root_quadratic_nine (ε := 1) hasDerivAt_complex_arctan_one_add_one_mul_sq hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by norm_num) (by rw [k2]; field_simp)
      ha b0 d0 (by linear_combination hc) hu (right_ne_zero_of_mul hJ) (not_or.1 h3.1.2).2 (by simpa using h1) (by simpa [← sub_eq_add_neg] using h2.2)
      (by simpa [← sub_eq_add_neg] using h3.2)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]
    try ring

/-- 1.1.2.3 #27 fails over ℝ at `a = b = d = 1`, `c = 9`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then 9 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p3, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (1) (show (9 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- 1.1.2.3 #27 fails over ℂ at `a = b = d = 1`, `c = 9`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then 9 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (9 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

theorem rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "c" then 9 else 1) (by constants_off_cuts [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (9 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule027OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- Keep the printed expression, ask for a value of `a^(1/3)`, and leave out the cuts of the inverse tangents. -/
def rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.conditions ++ [.defined (.pow (.var "a") (.pow (.int 3) (.int (-1))))]
  offCutComplex := [.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2)) (.var "x")) (.pow (.int 3) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.pow (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))))) (.int 2)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2))),
    .app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.app2 .add (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1)))))))) (.pow (.app2 .mul (.app2 .mul (.pow (.var "a") (.pow (.int 3) (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "a") (.int (-1)))) (.int 2))) (.var "x")) (.int (-1)))) (.int 2))]
  description := "Cube-root antiderivative with c = 9 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, -, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  obtain ⟨k0, hne, v1, v2, v3⟩ := principal_cube_root_quadratic_nine_varies (ε := -1) (k := ComplexFunctions.sqrt (-1 * env "b" * (env "a")⁻¹))
    (t := t) (by norm_num) (by rw [complex_sqrt_sq]; field_simp) ha b0 (hF.mono fun v hv => hv.1)
  have A0 : env "a" ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have A2 := pow_ne_zero 2 A0
  have three0 : (3 : ℂ) ≠ 0 := three_ne_zero
  rcases he with rfl | rfl | rfl
  · refine ⟨.of_forall fun v => ?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one] using v1⟩
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, not_false_eq_true, true_or, true_and]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v2⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A2, three0, hu.1, hv, not_false_eq_true, true_or, true_and, and_true, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using v3⟩
    filter_upwards [hne, nhdsWithin_le_nhds hF] with v hv hu
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, ha, hm, k0, A0, hu.1, hv, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, inv_three_int_or_iff, or_iff_of_two_thirds_not_int, complexWithHeads_powDefined_third_iff,
    complexWithHeads_powDefined_two_thirds_iff, two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨-, hc, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0, ha⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have k2 := complex_sqrt_sq (-1 * env "b" * (env "a")⁻¹)
  generalize ComplexFunctions.sqrt (-1 * env "b" * (env "a")⁻¹) = k at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have A0 : a ^ (3⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have A2 := pow_ne_zero 2 A0
  have r0 := complex_sqrt_three_ne_zero
  have three0 : (3 : ℂ) ≠ 0 := three_ne_zero
  have four0 : (4 : ℂ) ≠ 0 := by norm_num
  have twelve0 : (12 : ℂ) ≠ 0 := by norm_num
  simp only [hm, ha, a0, A0, A2, d0, r0, three0, four0, twelve0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨?_, ?_⟩
  · filter_upwards [hC] with v ⟨h1, h2, h3⟩
    exact ⟨⟨fd _ h1, h2.1, fd _ h2.2⟩, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hC.self_of_nhds
    obtain ⟨hu, hJ⟩ := hF.self_of_nhds
    have D := hasDerivAt_principal_cube_root_quadratic_nine (ε := -1) hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (by simpa using hasDerivAt_complex_arctan_one_add_one_mul_sq) (by norm_num) (by rw [k2]; field_simp)
      ha b0 d0 (by linear_combination hc) hu (right_ne_zero_of_mul hJ) (not_or.1 h3.1.2).2 (by simpa using h1) (by simpa [← sub_eq_add_neg] using h2.2)
      (by simpa [← sub_eq_add_neg] using h3.2)
    refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
    simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]
    try ring

/-- 1.1.2.3 #28 fails over ℝ at `a = d = 1`, `b = -1`, `c = -9`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "b" then -1 else if s = "c" then -9 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p3, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (-1) (show (-9 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- 1.1.2.3 #28 fails over ℂ at `a = d = 1`, `b = -1`, `c = -9`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "b" then -1 else if s = "c" then -9 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (-1) (show (-9 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

theorem rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  have pd := complexWithHeads_powDefined_third_iff .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "b" then -1 else if s = "c" then -9 else 1) (by constants_off_cuts [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, pd, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_three_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (-1) (show (-9 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule028OneOverProductOfCubeRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, not_true_eq_false, or_self, and_false, false_and] at h

/-- Keep the printed expression and leave out the cuts of its inverse tangents. -/
def rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2)) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 2))) (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.pow (.pow (.app2 .mul (.pow (.var "b") (.int 2)) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.int 3)) (.var "x")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)))]
  description := "Fourth-root antiderivative with c = 2 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ⟨-, -, hm1, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  rcases he with rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_pos_varies (ε := 1) (t := t) (by norm_num) hq b0 q0 (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hu v0
    replace v0 : v ≠ 0 := by simpa using v0
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu.1, q3, v0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, complex_sqrt_eq_fourth_root_sq (_ + _), Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_pos_varies (ε := -1) (t := t) (by norm_num) hq b0 q0 (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF, eventually_ne_zero_linear 0 (one_ne_zero (α := ℂ)) t] with v hu v0
    replace v0 : v ≠ 0 := by simpa using v0
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu.1, q3, v0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, -, hm1, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl hm2
  have hq : ((env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have q3 := pow_ne_zero 3 q0
  generalize (env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, a0, q0, q3, d0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  obtain ⟨hu, hJ⟩ := hF.self_of_nhds
  obtain ⟨w0, W', hW, hW'⟩ := complex_fourth_root_of_quadratic hu
  have D := hasDerivAt_fourth_root_quadratic_pos hW hW' (complex_fourth_root_pow_four _) hq b0 q0 w0 (fun h => h1.1.2.2 (.inl h)) d0 (by linear_combination hc) (right_ne_zero_of_mul hJ)
      (by simpa using h1.2) (by simpa [← sub_eq_add_neg] using h2.2)
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]

/-- 1.1.2.3 #29 fails over ℝ at `a = b = d = 1`, `c = 2`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "c" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_pos_and_ne_zero (1) (show (2 : ℝ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

/-- 1.1.2.3 #29 fails over ℂ at `a = b = d = 1`, `c = 2`: the integrand is defined near `x = 0`, and the printed result
divides by `x`. -/
theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "c" then 2 else 1) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (2 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

theorem rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "c" then 2 else 1) (by constants_off_cuts [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 0 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff,
      exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    filter_upwards [eventually_quadratic_mem_slitPlane_and_ne_zero (1) (show (2 : ℂ) ≠ 0 by norm_num)] with v ⟨h1, h2⟩
    rw [one_mul] at h1; exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule029OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    simp only [pn, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, mul_zero, zero_mul, not_true_eq_false, or_self, and_false, false_and] at h

/-- Keep the printed expression and leave out the cuts of its inverse tangents. -/
def rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm with
  id := rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  offCutComplex := [.app2 .add (.int 1) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)),
    .app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))) (.var "x")) (.pow (.app2 .mul (.app2 .root (.int 2) (.int 2)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 1) (.pow (.int 4) (.int (-1)))))) (.int (-1)))) (.int 2)))]
  description := "Fourth-root antiderivative with c = 2 a d/b, off the cuts of its inverse tangents" }

def rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.conditions rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.body rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.offCutComplex := by
  refine branchCutsAreThin_of_defined_near_and_varying fun env hc t hF e he => ?_
  simp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF he
  read_rule at hc hF
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF
  obtain ⟨-, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = -env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  rcases he with rfl | rfl
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_neg_varies (ε := 1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu.1, s0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]
  · refine ⟨?_, by simpa [evalWithPowers, pr, sq, Complex.cpow_neg_one, ← sub_eq_add_neg] using fourth_root_quadratic_neg_varies (ε := -1) (t := t) (by norm_num) hq b0 q0 (complex_sqrt_sq 2) (hF.mono fun v hv => hv.1)⟩
    filter_upwards [nhdsWithin_le_nhds hF] with v hu
    have w0 := (complex_fourth_root_of_quadratic hu.1).1
    read_rule
    simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self]
    simp only [a0, hm, hu.1, s0, w0, not_false_eq_true, true_or, true_and, mul_eq_zero, or_self]

theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_holds_complex : rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed rfl rfl (by simp [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate]) (by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate.heads])
    rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate_thin fun E env hc t hF hC => ?_
  simp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedFormAwayFromBranchCutsNondegenerate, rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc, forall_eq_or_imp, forall_eq] at hc hF hC ⊢
  read_rule at hc hF hC ⊢
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex E
  simp only [pr, pn, Complex.cpow_neg_one, Complex.cpow_two, toInt, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_two_iff,
    exists_int_eq_neg_one_and_true_iff, exists_int_eq_three_iff, inv_four_int_or_iff, complexWithHeads_powDefined_fourth_iff, Complex.cpow_ofNat,
    complex_sqrt_eq_fourth_root_sq (_ + _), two_mem_slitPlane, three_mem_slitPlane, sq, sr, ac, ad, fa, lt, one_mul, true_or, true_and, and_true, or_self] at hc hF hC ⊢
  obtain ⟨hc, ⟨-, hm1, -, hm2⟩, a0, b0, -, d0⟩ := hc
  simp only [Complex.zero_re] at hm2
  have hm : -1 * env "b" ^ 2 * (env "a")⁻¹ ∈ Complex.slitPlane := .inl (by rw [neg_one_mul, neg_mul, Complex.neg_re]; linarith)
  have hq : ((-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ)) ^ 4 * env "a" = -env "b" ^ 2 := by rw [complex_fourth_root_pow_four]; field_simp
  have q0 : (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero hm))
  have s0 : ComplexFunctions.sqrt 2 ≠ 0 := fun h => by have := complex_sqrt_sq 2; norm_num [h] at this
  generalize (-1 * env "b" ^ 2 * (env "a")⁻¹) ^ (4⁻¹ : ℂ) = q at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have two0 : (2 : ℂ) ≠ 0 := two_ne_zero
  simp only [hm, a0, q0, s0, d0, two0, mul_eq_zero, not_false_eq_true, true_or, true_and, and_true, or_false, false_or] at hC ⊢
  refine ⟨hC.mono fun v ⟨h1, h2⟩ => ⟨⟨h1.1, h1.2⟩, h2.1, fd _ h2.2⟩, ?_⟩
  obtain ⟨h1, h2⟩ := hC.self_of_nhds
  obtain ⟨hu, hJ⟩ := hF.self_of_nhds
  obtain ⟨w0, W', hW, hW'⟩ := complex_fourth_root_of_quadratic hu
  have D := hasDerivAt_fourth_root_quadratic_neg hW hW' (complex_fourth_root_pow_four _) hq b0 q0 w0 (complex_sqrt_sq 2) d0 (by linear_combination hc) (right_ne_zero_of_mul hJ)
      (by simpa using h1.2) h2.2
  refine D.congr_of_eventuallyEq (.of_forall fun v => ?_)
  simp only [neg_mul, one_mul, neg_neg, ← sub_eq_add_neg]

/-- The argument `2/(√2 · 3^(1/4))` is at least 1. -/
theorem one_le_rule_thirty_argument : 1 ≤ 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ := by
  have h2 : 0 < √2 := by positivity
  have h3 : (0 : ℝ) < 3 ^ (4⁻¹ : ℝ) := by positivity
  have h4 : ((3 : ℝ) ^ (4⁻¹ : ℝ)) ^ 4 = 3 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h : √2 * 3 ^ (4⁻¹ : ℝ) ≤ 2 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [mul_pow, h4, show (√2) ^ 4 = (√2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact h

/-- 1.1.2.3 #30 fails over ℝ at `a = -1`, `b = d = 1`, `c = -2` and `x = 2`: the integrand is defined there, and the argument
of the printed `arctanh`, `2/(√2 · 3^(1/4))`, is more than 1. -/
theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_real : ¬rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .real := by
  obtain ⟨pr, pn, toInt, lt, p3, p4⟩ := root_quadratic_readings_real
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) 2 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Real.rpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, p4, Real.rpow_neg_one, Real.rpow_two, intValue?_eq_some_iff, exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff,
      exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℝ => -1 + v ^ 2) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℝ => -2 + v ^ 2) 2 := by fun_prop
    filter_upwards [c1.eventually (lt_mem_nhds (a := 0) (by norm_num)), c2.eventually_ne (show (-2 + 2 ^ 2 : ℝ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Real.rpow_pos_of_pos h1 _).ne' h2⟩
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr] at h
    change _ * _ * (√2 * _) ^ (-1 : ℝ) < 1 at h
    refine h.not_ge (one_le_rule_thirty_argument.trans_eq ?_)
    norm_num [Real.rpow_neg_one]

/-- 1.1.2.3 #30 fails over ℂ at `a = -1`, `b = d = 1`, `c = -2` and `x = 2`: the integrand is defined there, and the argument
of the printed `arctanh`, `2/(√2 · 3^(1/4))`, is on its branch cut. -/
theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_complex : ¬rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsForAllExponents .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_antiderivativeHoldsForAllExponents_of_result_not_defined (I := FieldInterpretation.complex.withHeadInterpretation .none)
    (P := PowerExtension.complexWithHeads .none) (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) 2 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => -2 + v ^ 2) 2 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (-2 + 2 ^ 2 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
    have e : 1 - (-1 * 1 ^ 2 * (-1 : ℂ)⁻¹) ^ (4⁻¹ : ℂ) * 2 * (ComplexFunctions.sqrt 2 * (-1 + 1 * 2 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
        ((1 - 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ : ℝ) : ℂ) := by
      have h2 : ComplexFunctions.sqrt 2 = ((√2 : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, ComplexFunctions.sqrt, Complex.ofReal_cpow (by norm_num)]
        norm_num
      have h3 : (-1 + 1 * 2 ^ 2 : ℂ) ^ (1 * 4⁻¹ : ℂ) = ((3 ^ (4⁻¹ : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by norm_num)]
        norm_num
      rw [h2, h3]
      norm_num
    change _ - _ ∈ Complex.slitPlane at h
    rw [e, Complex.ofReal_mem_slitPlane] at h
    linarith [one_le_rule_thirty_argument]

theorem rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm_not_holds_with_principal_values : ¬rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm.HoldsWithPrincipalValues .complex := by
  obtain ⟨pr, pn, toInt, sq, sr, ac, ad, fa, fd, lt⟩ := root_quadratic_readings_complex .none
  refine not_holdsWithPrincipalValues_of_result_not_defined (x := "x") rfl rfl (fun s => if s = "a" then -1 else if s = "c" then -2 else 1) (by constants_off_cuts [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]) 2 ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, lt, pr, Complex.cpow_neg_one]
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm]
    read_rule
    simp only [pr, pn, toInt, complexWithHeads_powDefined_fourth_iff, Complex.cpow_neg_one, Complex.cpow_two, intValue?_eq_some_iff,
      exists_int_eq_neg_one_iff, exists_int_eq_neg_one_and_true_iff, exists_int_eq_two_iff, inv_four_int_or_iff, one_mul, true_or, true_and, and_true, or_self]
    have c1 : ContinuousAt (fun v : ℂ => -1 + v ^ 2) 2 := by fun_prop
    have c2 : ContinuousAt (fun v : ℂ => -2 + v ^ 2) 2 := by fun_prop
    filter_upwards [c1.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.slitPlane])),
      c2.eventually_ne (show (-2 + 2 ^ 2 : ℂ) ≠ 0 by norm_num)] with v h1 h2
    exact ⟨h1, mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl (Complex.slitPlane_ne_zero h1))) h2⟩
  · dsimp only [rubi01_01_02_03Rule030OneOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialClosedForm] at h
    read_rule at h
    replace h := h.2.2.2.2
    simp only [pr, sq, Complex.cpow_neg_one, Complex.cpow_two] at h
    have e : 1 - (-1 * 1 ^ 2 * (-1 : ℂ)⁻¹) ^ (4⁻¹ : ℂ) * 2 * (ComplexFunctions.sqrt 2 * (-1 + 1 * 2 ^ 2) ^ (1 * 4⁻¹ : ℂ))⁻¹ =
        ((1 - 2 * (√2 * 3 ^ (4⁻¹ : ℝ))⁻¹ : ℝ) : ℂ) := by
      have h2 : ComplexFunctions.sqrt 2 = ((√2 : ℝ) : ℂ) := by
        rw [Real.sqrt_eq_rpow, ComplexFunctions.sqrt, Complex.ofReal_cpow (by norm_num)]
        norm_num
      have h3 : (-1 + 1 * 2 ^ 2 : ℂ) ^ (1 * 4⁻¹ : ℂ) = ((3 ^ (4⁻¹ : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_cpow (by norm_num)]
        norm_num
      rw [h2, h3]
      norm_num
    change _ - _ ∈ Complex.slitPlane at h
    rw [e, Complex.ofReal_mem_slitPlane] at h
    linarith [one_le_rule_thirty_argument]

end OSR.Rubi

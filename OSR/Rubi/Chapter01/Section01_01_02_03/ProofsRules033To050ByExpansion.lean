module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.LinearCombinationNear
import OSR.FractionalPower.RealCounterexample
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.FourthRootQuadratic
import OSR.Toolkit.LogAbs
import OSR.Toolkit.QuarticPositive
import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.RealRule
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

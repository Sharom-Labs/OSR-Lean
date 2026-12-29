module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedRule101
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.LinearCombinationNear

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.8: proofs of the rules with wider conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- A defined constant root is enough: it may vanish, since the written
fractions only invert sums or products containing that root. -/
def rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot : CalculusRule :=
  { rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients with
    id := "integration.rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot"
    legacyId := rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients.legacyId
    conditions := [.ne (.var "e") (.int 0), .ne (.var "d") (.int 0), .ne (.var "b") (.int 0),
      .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.int 2))] }

private theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.conditions rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.body rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.result rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.integrals := by
  refine L.linear_combination_holds_away_from_excluded [] (by decide) fun env hc x hN => ?_
  simp only [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, ExcludedExpressionsNonzero, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hN ⊢
  generalize env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "b" = b at *
  obtain ⟨H1, H3, H5, _, Hr⟩ := hc
  rw [L.pow.pow_neg_one] at Hr
  have hF := hN.self_of_nhds
  obtain ⟨H7, H8, H9⟩ := hF
  have hr1 : c + d * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := c) (b := d) (f := fun y => c + d * y)
      (hN.mono fun y hy => by
      obtain ⟨_, H, _⟩ := hy
      exact H) (fun y => by ring) H3
  have hr2 : e * x ≠ 0 := L.linear_base_ne_zero_of_eventually_defined (a := 0) (b := e) (f := fun y => e * y)
      (hN.mono fun y hy => by
      obtain ⟨H, _, _⟩ := hy
      exact H) (fun y => by ring) H1
  have hq_1 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  have hn1 : x + I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x - I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn2 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a
        * b⁻¹) 2 + x) = I.root (c + d * x) 2 * I.root (e * x) 2 * (x + I.root (-1 * a
        * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero ((L.root_ne_zero H8 hr1)) ((L.root_ne_zero H7 hr2))) (hn1)
  have hn3 : x - I.root (-1 * a * b⁻¹) 2 ≠ 0 := fun h => H9 (by
    linear_combination (b * I.root (c + d * x) 2 * (x + I.root (-1 * a * b⁻¹) 2))
        * h + I.root (c + d * x) 2 * hq_1)
  have hn4 : I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) ≠ 0 := by
    rw [show I.root (e * x) 2 * I.root (c + d * x) 2 * (I.root (-1 * a * b⁻¹) 2 + -1 * x) = (-1)
        * I.root (c + d * x) 2 * I.root (e * x) 2 * (x - I.root (-1 * a * b⁻¹) 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ((L.root_ne_zero H8 hr1))) ((L.root_ne_zero H7 hr2))) (hn3)
  refine ⟨⟨⟨⟨⟨H7, H8⟩, H5, Hr⟩, hn2⟩, ⟨⟨H7, H8⟩, H5,
      Hr⟩, hn4⟩, ⟨mul_ne_zero (by norm_num) (H5),
      mul_ne_zero (by norm_num) (H5)⟩, ?_⟩
  have hn5 : x ≠ 0 := fun h => hr2 (by linear_combination e * h)
  have hx2 : I.root (c + d * x) 2 ≠ 0 := (L.root_ne_zero H8 hr1)
  have hx3 : I.root (e * x) 2 ≠ 0 := (L.root_ne_zero H7 hr2)
  have hn6 : I.root (-1 * a * b⁻¹) 2 + x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : I.root (-1 * a * b⁻¹) 2 + -1 * x ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn8 : a + b * x ^ 2 ≠ 0 := fun h => H9 (by linear_combination I.root (c + d * x) 2 * h)
  have hn9 : a + b * x ^ 2 ≠ 0 := fun h => hn8 (by linear_combination h)
  have hs1 := L.root_sq _ H7
  have hd1 : x ≠ 0 := hn5
  have hs2 := L.root_sq _ H8
  have hs3 : b * I.root (-1 * a * b⁻¹) 2 ^ 2 = -a := by
    rw [L.root_sq _ Hr]; field_simp
  generalize I.root (e * x) 2 = X1 at *
  generalize I.root (c + d * x) 2 = X2 at *
  generalize I.root (-1 * a * b⁻¹) 2 = X3 at *
  obtain rfl : e = X1 ^ 2 / x := (eq_div_iff hd1).2 (by linear_combination -hs1)
  have hv_hs1 := (div_ne_zero_iff.1 H1).1
  obtain rfl : c = -(d * x) + X2 ^ 2 := by linear_combination -hs2
  obtain rfl : a = -(b * X3 ^ 2) := by linear_combination hs3
  generalize eD1 : X3 + x = D1 at *
  generalize eD2 : X3 + -1 * x = D2 at *
  generalize eD3 : (-(b * X3 ^ 2)) + b * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

def rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot_holds_complex : rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated []
    [("a", [([], 4)]), ("c", [([], 2)]), ("x", [([], 2)])]
    ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.heads],
      fun E _ => rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E)⟩
    (by decide) (.inl (by decide)) (.inl rfl)

/-- The repeated-root case is admitted at a defined source point. -/
theorem rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot_instance_complex :
    let env : String → ℂ := fun k => if k = "a" ∨ k = "c" then 0 else 1
    (∀ c ∈ rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot.body := by
  norm_num [rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionWithDefinedRoot, rubi01_01_02_08Rule101SqrtXOverProductOfSqrtLinearAndQuadraticBinomialExpansionAnyCoefficients, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Complex.cpow_natCast,
    Complex.cpow_neg_one, Complex.mul_re, Complex.mul_im, intValue?_eq_some_iff, ComplexFunctions.sqrt]

end OSR.Rubi

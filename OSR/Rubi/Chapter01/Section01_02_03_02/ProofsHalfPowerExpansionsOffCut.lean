module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.HalfPowerExpansionOnSlit
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.2.3.2: expansions in the half power, without exponent parity tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.2 #33: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_02Rule023XPowerOverTrinomialExpansion with
  id := "integration.rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.2 #33, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.int 0)]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.result rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.integrals := by
  refine L.linear_combination_on_x_slit H (by decide) fun env hc _ x hF hHalf => ?_
  simp only [rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule023XPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨⟨⟨hc0, h1⟩, -⟩, h2⟩, hr0⟩ := hc
  have hm : P.powDefined x m := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  obtain ⟨hz, hZ⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-3) 0 (m + -1 * 3 * n * 2⁻¹) hm hy
    (by push_cast; ring)
  rw [hZ]
  generalize P.pow x m = M at *
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- RUBI 1.2.3.2 #34: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_02Rule024XPowerOverTrinomialExpansion with
  id := "integration.rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.2 #34, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.int 0)]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.result rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.integrals := by
  refine L.linear_combination_on_x_slit H (by decide) fun env hc _ x hF hHalf => ?_
  simp only [rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule024XPowerOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨⟨⟨hc0, h1⟩, -⟩, h2⟩, hr0⟩ := hc
  have hm : P.powDefined x m := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  obtain ⟨hz, hZ⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 (-1) 0 (m + -1 * n * 2⁻¹) hm hy
    (by push_cast; ring)
  rw [hZ]
  generalize P.pow x m = M at *
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- Odd exponent `n = 1`, `n2 = 2`, and `x = 1` with all remaining coefficients 1,
except for `f = -1` in the two scaled-power examples. -/
private def oddHalfPowerSample : String → ℂ
  | "n2" => 2
  | "f" => -1
  | _ => 1

private theorem rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_02Rule023XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule023XPowerOverTrinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]

private theorem rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_02Rule024XPowerOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_02Rule024XPowerOverTrinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]

end OSR.Rubi

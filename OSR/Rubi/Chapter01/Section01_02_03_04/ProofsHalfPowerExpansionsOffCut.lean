module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules039To044OfXPowerAndBinomialOverBinomialOrTrinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.HalfPowerExpansionOnSlit
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.2.3.4: expansions in the half power, without exponent parity tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.4 #109: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion with
  id := "integration.rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.4 #109, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.int 0)]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.result rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_on_x_slit H (by decide) fun env hc _ x hF hHalf => ?_
  simp only [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- RUBI 1.2.3.4 #111: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion with
  id := "integration.rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.4 #111, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .root (.app2 .mul (.var "a") (.var "c")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 2)) (.int 0)]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.result rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_on_x_slit H (by decide) fun env hc _ x hF hHalf => ?_
  simp only [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨h1, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
  have hfx : P.powDefined (f * x) m := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hF : a + b * P.pow x (n * 2⁻¹) ^ 2 + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  have hYn := L.alg.ne_zero _ _ hx
  rw [hY] at hYn
  have hY0 : P.pow x (n * 2⁻¹) ≠ 0 := fun h => hYn (by rw [h]; ring)
  have hs1 := L.root_sq _ h1
  have hs2 := L.root_sq _ h2
  clear hY hY2 hYn
  generalize P.pow x (n * 2⁻¹) = X at *
  generalize hqv : I.root (a * c) 2 = q at *
  generalize hrv : I.root (2 * c * q + -1 * b * c) 2 = r at *
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact pow_ne_zero 2 hq0 (by rw [hs1, mul_zero])
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c⁻¹ * ((q + -1 * r * X + c * X ^ 2) * (q + r * X + c * X ^ 2)) := by
    rw [eq_inv_mul_iff_mul_eq₀ hc0]
    linear_combination -hs1 + X ^ 2 * hs2
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * q * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hq0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 hF hqv hrv h1 h2 hk
  generalize e1 : q + -1 * r * X + c * X ^ 2 = D1 at *
  generalize e2 : q + r * X + c * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- Odd exponent `n = 1`, `n2 = 2`, and `x = 1` with all remaining coefficients 1,
except for `f = -1` in the two scaled-power examples. -/
private def oddHalfPowerSample : String → ℂ
  | "n2" => 2
  | "f" => -1
  | _ => 1

private theorem rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule039XPowerTimesBinomialOverTrinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]
  exact ⟨1, by norm_num⟩

private theorem rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_04Rule041XPowerTimesBinomialOverTrinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]
  exact ⟨1, by norm_num⟩

end OSR.Rubi

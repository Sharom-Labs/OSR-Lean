module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
public import OSR.Toolkit.LinearCombinationNear
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.HalfPowerExpansionOnSlit
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.2.3.3: expansions in the half power, without exponent parity tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.3 #60: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_03Rule017BinomialOverBinomialExpansion with
  id := "integration.rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.3 #60, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "e") (.int 0),
    .defined (.app2 .root (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "e")) (.int 2))]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.result rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.integrals := by
  refine L.linear_combination_on_x_slit H (by decide) fun env hc hv x hF hHalf => ?_
  simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule017BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h1 : I.rootDefined (2 * d * e) 2 := by tauto
  have hl : c ≠ 0 := by tauto
  have ho : e ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hs1 := L.root_sq _ h1
  generalize I.root (2 * d * e) 2 = r at *
  have hf : e ^ 2 * (a + c * (X ^ 2) ^ 2) = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) := by
    linear_combination -he + c * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = c * ((d + r * X + e * X ^ 2) * (d + -1 * r * X + e * X ^ 2)) * (e ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' hs1 h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + r * X + e * X ^ 2 = D1 at *
  generalize e2 : d + -1 * r * X + e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- RUBI 1.2.3.3 #62: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_03Rule019BinomialOverBinomialExpansion with
  id := "integration.rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.3 #62, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .defined (.pow (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.pow (.int 4) (.int (-1))))]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (N : InterpretationLawsNearPoint I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.result rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.integrals := by
  have L := N.toInterpretationLaws
  refine L.linear_combination_on_x_slit H (by decide) fun env hc hv x hF hHalf => ?_
  simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule019BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hv hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain rfl : n2 = 2 * n := by tauto
  have hx : P.powDefined x n := by tauto
  obtain ⟨hy, hY⟩ := hHalf n
  clear hHalf
  have hY2 := L.pow_two_mul hx
  simp only [hY2, hY] at hF ⊢
  have hT : a + c * (P.pow x (n * 2⁻¹) ^ 2) ^ 2 ≠ 0 := by tauto
  generalize P.pow x (n * 2⁻¹) = X at *
  have h4 : ¬∃ n : ℤ, (4 : 𝕜)⁻¹ = n ∧ (n < 0 → ¬a * c⁻¹ = 0) :=
    InterpretationLaws.not_exists_int_and_of_not_dvd 1 4 (by norm_num) (by norm_num)
  have hp : P.powDefined (a * c⁻¹) (4⁻¹) := hv.2.resolve_left h4
  have hc0 : c ≠ 0 := by tauto
  have h2 : I.rootDefined (2 : 𝕜) 2 := N.rootDefined_ofNat 2
  have hq0 := L.alg.ne_zero _ _ hp
  have hs0 := L.root_ne_zero h2 two_ne_zero
  have hs2 := L.root_sq _ h2
  have hq4 : P.pow (a * c⁻¹) (4⁻¹) ^ 4 = a * c⁻¹ := by
    have h := (L.alg.mul_int _ (4⁻¹) 4 hp).2
    rw [Int.cast_ofNat, inv_mul_cancel₀ (by norm_num), L.pow.pow_one] at h
    exact_mod_cast h.symm
  generalize P.pow (a * c⁻¹) (4⁻¹) = q at *
  generalize I.root (2 : 𝕜) 2 = s at *
  have hf : a + c * (X ^ 2) ^ 2 =
      c * ((q ^ 2 + -1 * s * q * X + X ^ 2) * (q ^ 2 + s * q * X + X ^ 2)) := by
    have h5 : a = c * q ^ 4 := by rw [hq4]; field_simp
    rw [h5]
    linear_combination c * q ^ 2 * X ^ 2 * hs2
  rw [hf] at hT ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hT)
  have hk : 2 * s * c * q ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs0) hc0) (pow_ne_zero 3 hq0)
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hT hs2 hq4 hk h4 h2 hp
  clear hc hv hF
  generalize e1 : q ^ 2 + -1 * s * q * X + X ^ 2 = D1 at *
  generalize e2 : q ^ 2 + s * q * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLawsNearPoint.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- RUBI 1.2.3.3 #69: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_03Rule027BinomialOverTrinomialExpansion with
  id := "integration.rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.3 #69, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.var "a") (.pow (.var "c") (.int (-1)))) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "c") (.int (-1))))) (.int 2)) (.int 0)]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.result rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.integrals := by
  refine L.linear_combination_on_x_slit H (by decide) fun env hc _ x hF hHalf => ?_
  simp only [rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule027BinomialOverTrinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, ⟨⟨hc0, h1⟩, hq0⟩, ⟨-, h2⟩, hr0⟩ := hc
  have hx : P.powDefined x n := by tauto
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
  generalize hqv : I.root (a * c⁻¹) 2 = q at *
  generalize hrv : I.root (2 * q + -1 * b * c⁻¹) 2 = r at *
  have e3 : c * q ^ 2 = a := by rw [hs1]; field_simp
  have e4 : c * r ^ 2 = 2 * c * q - b := by rw [hs2]; field_simp; ring
  have hf : a + b * X ^ 2 + c * (X ^ 2) ^ 2 =
      c * ((q + -1 * r * X + X ^ 2) * (q + r * X + X ^ 2)) := by
    linear_combination -e3 + X ^ 2 * e4
  rw [hf] at hF ⊢
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hF)
  have hk : 2 * c * q * r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc0) hq0) hr0
  have hk' : 2 * c * r ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hc0) hr0
  refine ⟨by tauto, by tauto, ?_⟩
  clear hf hs1 hs2 e3 e4 hF hqv hrv h1 h2 hk hk'
  generalize e1 : q + -1 * r * X + X ^ 2 = D1 at *
  generalize e2 : q + r * X + X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  ring

theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

/-- Odd exponent `n = 1`, `n2 = 2`, and `x = 1` with all remaining coefficients 1,
except for `f = -1` in the two scaled-power examples. -/
private def oddHalfPowerSample : String → ℂ
  | "n2" => 2
  | "f" => -1
  | _ => 1

private theorem rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule017BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule017BinomialOverBinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]

private theorem rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule019BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule019BinomialOverBinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]

private theorem rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule027BinomialOverTrinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule027BinomialOverTrinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff, complex_sqrt_one]

end OSR.Rubi

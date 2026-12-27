module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
import OSR.Toolkit.HalfPowerPositiveRange
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Section 1.2.3.3 #61: a half-power partial fraction expansion -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
  {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 1.2.3.3 #61: expansion where the half power is defined off the cut of `x`. -/
def rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut : CalculusRule := {
  rubi01_02_03_03Rule018BinomialOverBinomialExpansion with
  id := "integration.rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut"
  offCutComplex := [.var "x"]
  description := "RUBI 1.2.3.3 #61, off the cut of x"
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.int 2))]
}

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.heads : List HeadSemantics := []

/-- Shared algebraic proof on the domain of the half power. -/
theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬ ∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.conditions
      (undefinedOnBranchCutsOf rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.body [.var "x"])
      rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.result rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.integrals := by
  refine L.linear_combination_on_x_slit H (by decide) fun env hc hv x hF hHalf => ?_
  simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule018BinomialOverBinomialExpansion, AllConditionsHold, ConditionHolds, DefinednessConditionsHold, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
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
  have h1 : I.rootDefined (-2 * d * e) 2 := by tauto
  have ho : d ≠ 0 := by tauto
  have he : c * d ^ 2 + -1 * a * e ^ 2 = 0 := by tauto
  have hl : a ≠ 0 := by
    rintro rfl
    have hc0 : c = 0 := by
      simp only [mul_zero, zero_mul, add_zero] at he
      exact (mul_eq_zero.mp he).resolve_right (pow_ne_zero 2 ho)
    simp [hc0] at hT
  have hs1 := L.root_sq _ h1
  generalize I.root (-2 * d * e) 2 = r at *
  have hf : d ^ 2 * (a + c * (X ^ 2) ^ 2) = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) := by
    linear_combination X ^ 4 * he + a * X ^ 2 * hs1
  obtain ⟨hf1, hf2⟩ := mul_ne_zero_iff.1
    (right_ne_zero_of_mul (hf ▸ mul_ne_zero (pow_ne_zero 2 ho) hT))
  have h2l := mul_ne_zero two_ne_zero hl
  refine ⟨by tauto, by tauto, ?_⟩
  have hv' : a + c * (X ^ 2) ^ 2 = a * ((d + -1 * r * X + -1 * e * X ^ 2) * (d + r * X + -1 * e * X ^ 2)) * (d ^ 2)⁻¹ := by
    rw [← hf]; field_simp
  rw [hv']
  clear hf hv' h1 he hT h2l
  clear hc hv hF
  generalize e1 : d + -1 * r * X + -1 * e * X ^ 2 = D1 at *
  generalize e2 : d + r * X + -1 * e * X ^ 2 = D2 at *
  field_simp
  subst e1 e2
  linear_combination (-2 * X ^ 2) * hs1

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.heads
      rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut .complex := by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.heads])
    (fun E => branchCutsAreThin_x E _ _) (.inl rfl) fun E => ?_
  exact rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.complexWithHeads E) root_defined_of_pow_defined_of_not_int_complex

open OSR.Calculus in
/-- `rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.withConstantsOffCut with id := "integration.rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut" }

/-- The heads of `rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut`. -/
noncomputable def rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.heads

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut_holds_complex : OSR.Rubi.rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCutWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut.heads]) rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_holds_off_all_cuts

/-- RUBI 1.2.3.3 #61: the real expansion on the positive half-line. -/
def rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument : CalculusRule :=
  { rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut with
    id := "integration.rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:61"
    offCutReal := [.var "x"]
    offCutComplex := []
    description := "RUBI 1.2.3.3 #61, for x > 0"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2)))
        (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "e") (.int 2)))) (.int 0),
      .ne (.var "d") (.int 0),
      .defined (.app2 .root (.app2 .mul (.app2 .mul (.int (-2)) (.var "d")) (.var "e")) (.int 2))] }

/-- The expansion uses only arithmetic and powers. -/
noncomputable def rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument.heads : List HeadSemantics := []

theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument.heads rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_reduction_on_pos_x ⟨rfl, rfl, rfl, rfl⟩ (fun E => ?_) fun E => ?_
  · refine branchCutsLeaveAPoint_x_of_trinomial E _ _ fun env hc ⟨t, hF⟩ => ?_
    have hn := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut])
    read_rule at hn
    have ht := hF.self_of_nhds
    have hrule (x : ℝ) :
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
          (Function.update env "x" x) rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument.body ↔
          ((PowerExtension.realWithHeads E).powDefined x (env "n")) ∧
          ((PowerExtension.realWithHeads E).powDefined x (2 * env "n")) ∧
          env "a" + 0 * x ^ env "n" + env "c" * x ^ (2 * env "n") ≠ 0 := by
      simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule018BinomialOverBinomialExpansion]
      read_rule
      simp only [hn, realWithHeads_pow, zero_mul, add_zero, real_inverse_defined_iff]
    have ht' := (hrule t).1 ht
    refine ⟨env "a", 0, env "c", env "n", ⟨t, by tauto⟩, fun x hx hQ => (hrule x).2 ?_⟩
    exact ⟨.inl hx, .inl hx, hQ⟩
  · exact rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_on_slit (InterpretationLaws.realWithHeads E) root_defined_of_pow_defined_of_not_int_real

/-- An odd order: `n = 1`, `n2 = 2`, `e = -1`, and `x = 4`; the other coefficients are 1. -/
private def oddHalfPowerSample : String → ℂ
  | "n2" => 2
  | "e" => -1
  | "x" => 4
  | _ => 1

private theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut_applies_complex :
    let r := rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerSample c) ∧
      DefinedWithPowers I P oddHalfPowerSample (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      evalWithPowers I P oddHalfPowerSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule018BinomialOverBinomialExpansion,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_ofNat,
      intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

/-- An odd order: `n = 1`, `n2 = 2`, `e = -1`, and `x = 4`; the other coefficients are 1. -/
private def oddHalfPowerRealSample : String → ℝ
  | "n2" => 2
  | "e" => -1
  | "x" => 4
  | _ => 1

private theorem rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument_applies_real :
    let r := rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P oddHalfPowerRealSample c) ∧
      DefinedWithPowers I P oddHalfPowerRealSample (undefinedOnBranchCutsOf r.body r.offCutReal) ∧
      evalWithPowers I P oddHalfPowerRealSample r.body ≠ 0 := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩, ?_⟩
  all_goals
    simp only [rubi01_02_03_03Rule018BinomialOverBinomialExpansionPositiveArgument, rubi01_02_03_03Rule018BinomialOverBinomialExpansionHalfPowerOffCut, rubi01_02_03_03Rule018BinomialOverBinomialExpansion,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [oddHalfPowerRealSample, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.real, PowerExtension.realWithHeads, Real.rpow_natCast,
      intValue?_eq_some_iff]

end OSR.Rubi

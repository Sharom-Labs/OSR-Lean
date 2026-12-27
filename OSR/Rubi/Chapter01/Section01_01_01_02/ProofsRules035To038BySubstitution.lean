module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules035To038
public import OSR.Toolkit.LinearCombinationPolynomials
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.CubeRootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: a cube root in the denominator -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedWithPowers I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.conditions F rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.result rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.integrals rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.substs := by
  refine L.toInterpretationLaws.substitution_holds_two_integrals (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [exprValue], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution, L.pow.pow_neg_one, String.reduceBEq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu : P.powDefined (env "c" + env "d" * x) (1 * 3⁻¹) := right_of_thirds_int_or (.inl rfl) hu'
  obtain ⟨e, u0, hy⟩ := L.hasDerivAt_cube_root_linear hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - R ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination -hR
  obtain ⟨f1, f2⟩ := cube_difference_factors_ne_zero hd w0 h
  have hH : ∀ᶠ y in 𝓝 y, R + -1 * y ≠ 0 ∧ R ^ 2 + R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + -1 * y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  have n2 : ¬2 * env "b" = 0 := mul_ne_zero two_ne_zero hb
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  exact inv_mul_cube_root_partial_fractions hb hd hR0 hK0 w0 u0 h

theorem rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedWithPowers I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.conditions F rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.result rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.integrals rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.substs := by
  refine L.toInterpretationLaws.substitution_holds_two_integrals (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, 3 * (2 * env "b")⁻¹, fun v => I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [exprValue], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution, L.pow.pow_neg_one, String.reduceBEq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu : P.powDefined (env "c" + env "d" * x) (1 * 3⁻¹) := right_of_thirds_int_or (.inl rfl) hu'
  obtain ⟨e, u0, hy⟩ := L.hasDerivAt_cube_root_linear hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹)
      (((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹) x :=
    (hl2.comp x h1).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - (-R) ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination hR
  obtain ⟨f1, f2⟩ := cube_difference_factors_ne_zero hd w0 h
  replace f1 : R + y ≠ 0 := fun h => f1 (by linear_combination -h)
  replace f2 : R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 := fun h => f2 (by linear_combination h)
  have hH : ∀ᶠ y in 𝓝 y, R + y ≠ 0 ∧ R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + -1 * R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  have n2 : ¬2 * env "b" = 0 := mul_ne_zero two_ne_zero hb
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  refine (inv_mul_cube_root_partial_fractions hb hd (neg_ne_zero.2 hR0) hK0 w0 u0 h).trans ?_
  rw [show -R + -1 * y = -(R + y) by ring, show (-R) ^ 2 + -R * y + y ^ 2 = R ^ 2 + -1 * R * y + y ^ 2 by ring,
    inv_neg]
  ring

theorem rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedWithPowers I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.conditions F rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.result rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.integrals rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.substs := by
  refine L.toInterpretationLaws.substitution_holds_two_integrals (by decide) fun env hc => ⟨-1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, -1 * 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [exprValue], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution, L.pow.pow_neg_one, String.reduceBEq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu2 : P.powDefined (env "c" + env "d" * x) (2 * 3⁻¹) := right_of_thirds_int_or (.inr rfl) hu'
  obtain ⟨hu, e2⟩ := L.pow_two_thirds_eq_cube_root_sq hu2
  rw [e2]
  obtain ⟨e, u0, hy⟩ := L.hasDerivAt_cube_root_linear hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - R ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination -hR
  obtain ⟨f1, f2⟩ := cube_difference_factors_ne_zero hd w0 h
  have hH : ∀ᶠ y in 𝓝 y, R + -1 * y ≠ 0 ∧ R ^ 2 + R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + -1 * y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R ^ 2 = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) (pow_ne_zero 2 hR0)
  have n2 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  exact inv_mul_cube_root_sq_partial_fractions hb hd hR0 hK0 w0 u0 h

theorem rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_of_laws [CharZero 𝕜] (L : PolynomialLawsNearPoint I P) {F : Expr}
    (hD : ∀ env, DefinedWithPowers I P env F → DefinedWithPowers I P env rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.body)
    (hV : ∀ env, evalWithPowers I P env F = evalWithPowers I P env rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.body)
    (hL : ∀ (env : String → 𝕜) (x : 𝕜), I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x) ≠ 0 →
      DefinedWithPowers I P (Function.update env "x" x) F → (I.lnDefined (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) ∧
        HasDerivAt I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.conditions F rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.result rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.integrals rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.substs := by
  refine L.toInterpretationLaws.substitution_holds_two_integrals (by decide) fun env hc => ⟨3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹, 3 * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"])⁻¹, fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹,
    fun v => P.pow (env "c" + env "d" * v) (1 * 3⁻¹), fun v => by simp [exprValue], fun x hF => ?_⟩
  have hl := fun h => hL env x h ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, hV, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  replace hF := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hD _ ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF))
  simp only [rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution, L.pow.pow_neg_one, String.reduceBEq, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, List.lookup,
    List.mem_cons, List.not_mem_nil, or_false, or_true, true_or, beq_self_eq_true] at hc hF ⊢
  obtain ⟨⟨kr, hR0⟩, ⟨-, -, hR⟩, ⟨kk, hK0⟩, hb, hd⟩ := hc
  obtain ⟨hu', hw⟩ := hF
  have w0 := left_ne_zero_of_mul hw
  have hu2 : P.powDefined (env "c" + env "d" * x) (2 * 3⁻¹) := right_of_thirds_int_or (.inr rfl) hu'
  obtain ⟨hu, e2⟩ := L.pow_two_thirds_eq_cube_root_sq hu2
  rw [e2]
  obtain ⟨e, u0, hy⟩ := L.hasDerivAt_cube_root_linear hu
  obtain ⟨hl1, hl2⟩ := hl (mul_ne_zero hK0 w0)
  have h1 : HasDerivAt (fun v => I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) (I.ext.fn "k" [env "a", env "b"] * env "b") x := by
    simpa using (((hasDerivAt_id x).const_mul (env "b")).const_add (env "a")).const_mul (I.ext.fn "k" [env "a", env "b"])
  have hA : HasDerivAt (fun v => -1 * I.ln (I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * v)) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹)
      (-1 * ((I.ext.fn "k" [env "a", env "b"] * (env "a" + env "b" * x))⁻¹ * (I.ext.fn "k" [env "a", env "b"] * env "b")) * (2 * env "b" * I.ext.fn "r" [env "b", env "c", env "a", env "d"] ^ 2)⁻¹) x :=
    ((hl2.comp x h1).const_mul (-1)).mul_const _
  generalize P.pow (env "c" + env "d" * x) (1 * 3⁻¹) = y at *
  generalize I.ext.fn "r" [env "b", env "c", env "a", env "d"] = R at *
  have h : env "b" * (y ^ 3 - (-R) ^ 3) = env "d" * (env "a" + env "b" * x) := by
    rw [e]
    field_simp at hR
    linear_combination hR
  obtain ⟨f1, f2⟩ := cube_difference_factors_ne_zero hd w0 h
  replace f1 : R + y ≠ 0 := fun h => f1 (by linear_combination -h)
  replace f2 : R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 := fun h => f2 (by linear_combination h)
  have hH : ∀ᶠ y in 𝓝 y, R + y ≠ 0 ∧ R ^ 2 + -1 * R * y + y ^ 2 ≠ 0 :=
    (ContinuousAt.eventually_ne (g := fun y => R + y) (by fun_prop) f1).and
      (ContinuousAt.eventually_ne (g := fun y => R ^ 2 + -1 * R * y + y ^ 2) (by fun_prop) f2)
  have n1 : ¬2 * env "b" * R ^ 2 = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) (pow_ne_zero 2 hR0)
  have n2 : ¬2 * env "b" * R = 0 := mul_ne_zero (mul_ne_zero two_ne_zero hb) hR0
  refine ⟨_, _, by tauto, hy, hH.mono fun u hu => by tauto, hA, ?_, by tauto⟩
  refine (inv_mul_cube_root_sq_partial_fractions hb hd (neg_ne_zero.2 hR0) hK0 w0 u0 h).trans ?_
  rw [show -R + -1 * y = -(R + y) by ring, show (-R) ^ 2 + -R * y + y ^ 2 = R ^ 2 + -1 * R * y + y ^ 2 by ring,
    inv_neg]
  ring

theorem rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, Int.cast_zero] at h
      tauto
    have hk' : (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution] using hk', (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rubi01_01_01_02Rule035OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x _ hF => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, evalArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, Int.cast_zero] at h
      tauto
    have hk' : (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution] using hk', (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rubi01_01_01_02Rule036OneOverProductOfLinearAndCubeRootOfLinearSubstitution_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x _ hF => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, evalArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, Int.cast_zero] at h
      tauto
    have hk' : (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution] using hk', (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rubi01_01_01_02Rule037OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x _ hF => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, evalArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

theorem rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution.heads], fun E _ => ⟨by
    refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
    obtain rfl := List.mem_singleton.1 he
    have hb : env "b" ≠ 0 := ne_zero_of_conditionHoldsWithPowers hc "b" (by simp [rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
    have hk : (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [env "a", env "b"] ≠ 0 := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, Int.cast_zero] at h
      tauto
    have hk' : (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "k" [env "a", env "b"] := by
      have h := hc (.ne (.fn "k" (.args [.var "a", .var "b"])) (.int 0)) (by simp [rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution])
      simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] at h
      tauto
    exact ⟨.of_forall fun v => by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution] using hk', (((HasNonzeroDerivativeNear.var t).const_mul hb).const_add (env "a")).const_mul hk⟩,
    rubi01_01_01_02Rule038OneOverProductOfLinearAndLinearToTwoThirdsSubstitution_holds_of_laws (.complexWithHeads E) (fun _ h => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h).1)
      (fun _ => evalWithPowers_undefinedOnBranchCutsOf _ _) fun env x _ hF => by
        have h := (((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hF).2 _ (List.mem_singleton_self _)).2
        simp only [evalWithPowers, evalArgumentsWithPowers, String.reduceEq, ne_eq, not_false_eq_true,
          Function.update_of_ne, Function.update_self] at h
        exact ⟨Complex.slitPlane_ne_zero h, Complex.hasDerivAt_log h⟩⟩⟩

end

end OSR.Rubi

module

public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Toolkit.LinearDenominatorLogCut
import OSR.Rubi.Chapter05.Section05_03_03.ProofsRules001To020OfLinearByReduction
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Integration by parts with an independent linear denominator -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The logarithmic primitive works for an independent linear denominator. -/
def rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator : CalculusRule :=
  { rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction with
    id := "integration.rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]
    offCutComplex := [linearDenominatorLogArgument, (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
    description := "Logarithmic reduction with independent denominator" }

def rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator.heads : List HeadSemantics := []

theorem rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator.heads rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator.heads])
    (fun E _ => by
      refine branchCutsAreThin_linearDenominatorLogArgument ?_ ?_
      · refine branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env _ => ?_
        by_cases c0 : env "c" = 0
        · right
          intro t _
          read_rule
          simp [c0]
        · left
          refine ⟨[.ne (.var "c") (.int 0)], ?_, branchCutsAreThin_arctan_of_deriv (z := (.app2 .mul (.var "c") (.var "x"))) ?_⟩
          · intro d hd
            obtain rfl := List.mem_singleton.1 hd
            read_rule
            exact c0
          · intro v hc t _
            read_rule at hc ⊢
            exact ⟨_, by simpa using (hasDerivAt_id' t).const_mul (v "c"), hc⟩
      · intro env t h
        simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction] at h
        read_rule at h
        exact h.2) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hcut
    simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction] at ht
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [linearDenominatorLogArgument] at hcut
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨hA, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := hc.1
    have hs := hcut.1
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have hsq := Complex.slitPlane_ne_zero hcut.2
    have g3 : HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)) (env "p")) _ t :=
      L.hasDerivAt_pow_comp (((hasDerivAt_arctan_comp_of_mem_slitPlane hd hcut.2).const_mul (env "b")).const_add (env "a")) (.inr hP)
    obtain ⟨k1, k2⟩ := Section05_03_03.hasDerivAt_ln_two_div_one_add d0 x0 hs
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := Complex.slitPlane_ne_zero hs
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * t)) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [mul_one]
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => ?_, ((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · change _ = _ * (FieldInterpretation.complex.withHeadInterpretation E).ln _ * _ + _
      ring
    · tauto
    · tauto
    · change _ + (_ * (_ * Complex.log _ * _) + _) = _
      beta_reduce
      rw [mul_pow]
      field_simp
      ring

/-- The logarithmic primitive works for an independent linear denominator. -/
def rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator : CalculusRule :=
  { rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction with
    id := "integration.rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator"
    conditions := [.ne (.var "d") (.int 0), .ne (.var "e") (.int 0)]
    offCutComplex := [linearDenominatorLogArgument, (.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))) (.int 2)))]
    description := "Logarithmic reduction with independent denominator" }

def rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator.heads : List HeadSemantics := []

theorem rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator.heads rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator .complex :=
  holdsForAllExponentsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator.heads])
    (fun E _ => by
      refine branchCutsAreThin_linearDenominatorLogArgument ?_ ?_
      · refine branchCutsAreThin_arctan_of_deriv (z := (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))) fun env _ t h => ?_
        simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction] at h
        read_rule at h ⊢
        have h0 : env "c" * t ≠ 0 := by tauto
        have c0 := left_ne_zero_of_mul h0
        have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by
          simpa using (hasDerivAt_id' t).const_mul (env "c")
        exact ⟨_, h0, hd.fun_inv h0, div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero _ h0)⟩
      · intro env t h
        simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction] at h
        read_rule at h
        exact h.2) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hcut
    simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction] at ht
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    simp only [linearDenominatorLogArgument] at hcut
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨⟨w0, hA⟩, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := hc.1
    have hs := hcut.1
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have hsq := one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (Complex.slitPlane_ne_zero hcut.2)
    have g3 : HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)⁻¹) (env "p")) _ t :=
      L.hasDerivAt_pow_comp (((hasDerivAt_arctan_inv hd w0 hcut.2).2.const_mul (env "b")).const_add (env "a")) (.inr hP)
    obtain ⟨k1, k2⟩ := Section05_03_03.hasDerivAt_ln_two_div_one_add d0 x0 hs
    have hl : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := Complex.slitPlane_ne_zero hs
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * t)⁻¹) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [mul_one]
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => ?_, ((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · change _ = _ * (FieldInterpretation.complex.withHeadInterpretation E).ln _ * _ + _
      ring
    · tauto
    · tauto
    · change _ + (_ * (_ * Complex.log _ * _) + _) = _
      beta_reduce
      rw [mul_pow]
      field_simp
      ring

-- Use a nonzero inverse-function coefficient and fix its power base to 1 at the sample point.
private noncomputable def independentTangentSampleComplex (reciprocal : Bool) : String → ℂ
  | "a" => 1 - FieldInterpretation.complex.arctan (1 / 2)
  | "x" => if reciprocal then 2 else 1 / 2
  | "e" => 3
  | _ => 1

private theorem tangent_denominator_instance_complex_1 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentTangentSampleComplex false
    let r := rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReductionIndependentDenominator, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentTangentSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

private theorem tangent_denominator_instance_complex_2 :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentTangentSampleComplex true
    let r := rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction.conditions[0]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReductionIndependentDenominator, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction, List.getElem!_cons_zero, List.getElem!_cons_succ,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, linearDenominatorLogArgument]
  read_rule
  norm_num [independentTangentSampleComplex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, Complex.slitPlane, Complex.cpow_neg_one, Complex.cpow_ofNat]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_02.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.ArctanLogarithm
import OSR.Toolkit.ArctanPowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.2: powers of `a + b arctan (c x)` over `x`, by parts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cut of the arctangent and where the `arctanh` in the result has a value. -/
theorem rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads) (by simp [rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads]) hE
      replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
      replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
      refine branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => ?_) fun env hc t hF => ?_
      · simp only [rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction] at hc ht
        read_rule at hc ht ⊢
        simp only [hi]
        have h1 := (hasDerivAt_id' t).const_mul (Complex.I * env "c")
        exact ⟨_, by tauto, h1, by simpa using hc⟩
      · refine ⟨fun v => 2 * (env "c" * v) * env "c", hF.mono fun v hv => ?_⟩
        have hv := hv.1
        simp only [rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction] at hc hv ⊢
        read_rule at hc hv ⊢
        have h1 : HasDerivAt (fun v => env "c" * v) (env "c") v := by simpa using (hasDerivAt_id' v).const_mul (env "c")
        have c0 : env "c" ≠ 0 := hc
        exact ⟨((h1).fun_pow 2 |>.const_add 1).congr_deriv (by push_cast; ring), mul_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero c0 hv.2)) c0⟩) fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads) (by simp [rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_02Rule003PowerOfLinearInArctanOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨hA, hP⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => Complex.I * env "c" * v) (Complex.I * env "c") t := by
      simpa using (hasDerivAt_id' t).const_mul (Complex.I * env "c")
    have hsq := Complex.slitPlane_ne_zero hcut.1
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)) (env "p")) _ t := (L.hasDerivAt_pow_comp (((hasDerivAt_arctan_comp_of_mem_slitPlane hd hcut.1).const_mul (env "b")).const_add (env "a")) (.inr hP))
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut.2
    have c0 : env "c" ≠ 0 := hc
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * t)) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [m2, mul_one]
    refine ⟨_, fun _ => -1 * 2 * env "b" * env "c" * env "p", _, fun v z => ?_, (g3.const_mul 2).fun_mul k3, ?_, ?_, ?_⟩
    · ring
    · tauto
    · tauto
    · beta_reduce
      rw [mul_pow]
      field_simp
      ring

/-- Off the branch cut of the arctangent and where the `arctanh` in the result has a value. -/
theorem rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads, Heads.imaginaryUnit])
    (fun E hE => by
      obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads) (by simp [rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads]) hE
      replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
      replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
      refine branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_deriv fun env hc t ht => ?_) fun env hc t hF => ?_
      · simp only [rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction] at hc ht
        read_rule at hc ht ⊢
        simp only [hi]
        have h1 := (hasDerivAt_id' t).const_mul (-1 * Complex.I * env "c")
        exact ⟨_, by tauto, h1, by simpa using left_ne_zero_of_mul ht.1.1.1⟩
      · refine ⟨fun v => 2 * (env "c" * v)⁻¹ * (-env "c" / (env "c" * v) ^ 2), hF.mono fun v hv => ?_⟩
        have hv := hv.1
        simp only [rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction] at hc hv ⊢
        read_rule at hc hv ⊢
        have h1 : HasDerivAt (fun v => env "c" * v) (env "c") v := by simpa using (hasDerivAt_id' v).const_mul (env "c")
        have w0 := hv.1.1.1
        have c0 := left_ne_zero_of_mul w0
        exact ⟨w0, ((h1.fun_inv w0).fun_pow 2 |>.const_add 1).congr_deriv (by push_cast; ring), mul_ne_zero (mul_ne_zero two_ne_zero (inv_ne_zero w0)) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero _ w0))⟩) fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads) (by simp [rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_02Rule004PowerOfLinearInArccotOverXReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨⟨w0, hA⟩, hP⟩, x0⟩ := ht
    have hI : HasDerivAt (fun v => Complex.I * env "c" * v) (Complex.I * env "c") t := by
      simpa using (hasDerivAt_id' t).const_mul (Complex.I * env "c")
    have hsq := one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (Complex.slitPlane_ne_zero hcut.1)
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)⁻¹) (env "p")) _ t := (L.hasDerivAt_pow_comp (((hasDerivAt_arctan_inv hd w0 hcut.1).2.const_mul (env "b")).const_add (env "a")) (.inr hP))
    have g4 : Complex.I * env "c" * t ≠ 1 := fun h => hsq (by linear_combination (env "c" * t) ^ 2 * Complex.I_sq - (Complex.I * env "c" * t + 1) * h)
    have g5 : 1 + Complex.I * env "c" * t ≠ 0 := fun h => hsq (by linear_combination (env "c" * t) ^ 2 * Complex.I_sq - (Complex.I * env "c" * t - 1) * h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut.2 using 1; ring) g5 g4
    have c0 := left_ne_zero_of_mul w0
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h8 : (PowerExtension.complexWithHeads E).powDefined (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * t)⁻¹) (env "p" + -1) := by
      simpa using L.pow.shift_defined _ _ (-1) hP
    simp only [m2, mul_one]
    refine ⟨_, fun _ => 2 * env "b" * env "c" * env "p", _, fun v z => ?_, (g3.const_mul 2).fun_mul k3, ?_, ?_, ?_⟩
    · ring
    · tauto
    · tauto
    · beta_reduce
      rw [mul_pow]
      field_simp
      ring

end OSR.Rubi

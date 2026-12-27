module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules003To016
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.ArctanLinear
import OSR.Toolkit.ArctanPolyLog
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.CutResultSeveral
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 5.3.3: powers of `a + b arctan (c x)` over `d + e x`, by parts
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.conditions rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.body rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.result rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting] at ht ⊢
  read_rule at ht ⊢
  exact ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by ring⟩

/-- The heads `rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting` uses. -/
def rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads : List HeadSemantics := []

theorem rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads], fun E _ => rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting.heads], fun E _ => rubi05_03_03Rule019LinearPowerTimesPowerOfLinearInArctanOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.conditions rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.body rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.result rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting] at ht ⊢
  read_rule at ht ⊢
  exact ⟨fun _ => 0, fun _ => 1, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, by tauto, by ring⟩

/-- The heads `rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting` uses. -/
def rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads : List HeadSemantics := []

theorem rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads], fun E _ => rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting.heads], fun E _ => rubi05_03_03Rule020LinearPowerTimesPowerOfLinearInArccotOfXPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- The logarithm of `2/(1 + e x/d)`. -/
theorem Section05_03_03.hasDerivAt_ln_two_div_one_add {d e t : ℂ} (d0 : d ≠ 0) (h : d + e * t ≠ 0) (hs : 2 * (1 + e * t * d⁻¹)⁻¹ ∈ Complex.slitPlane) :
    1 + e * t * d⁻¹ ≠ 0 ∧ HasDerivAt (fun v => Complex.log (2 * (1 + e * v * d⁻¹)⁻¹)) (-(e * (d + e * t)⁻¹)) t := by
  have h1 : 1 + e * t * d⁻¹ = (d + e * t) * d⁻¹ := by field_simp
  have h2 : 1 + e * t * d⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
  have hd : HasDerivAt (fun v => 1 + e * v * d⁻¹) (e * 1 * d⁻¹) t :=
    (((hasDerivAt_id' t).const_mul e).mul_const d⁻¹).const_add 1
  refine ⟨h2, (((hd.fun_inv h2).const_mul 2).clog hs).congr_deriv ?_⟩
  rw [h1]
  field_simp

/-- Both logarithms of 5.3.3 #3 and #4. -/
theorem Section05_03_03.hasDerivAt_ln_two_linear_fractional_arguments {c d e t : ℂ} (h : 1 + c ^ 2 * t ^ 2 ≠ 0) (hk : c ^ 2 * d ^ 2 + e ^ 2 ≠ 0)
    (h1 : 2 * (1 + -1 * Complex.I * c * t)⁻¹ ∈ Complex.slitPlane)
    (h2 : 2 * c * (d + e * t) * ((c * d + Complex.I * e) * (1 + -1 * Complex.I * c * t))⁻¹ ∈ Complex.slitPlane) :
    c * d + Complex.I * e ≠ 0 ∧ 1 + -1 * Complex.I * c * t ≠ 0 ∧ ∃ l₁ l₂ : ℂ,
      HasDerivAt (fun v => Complex.log (2 * (1 + -1 * Complex.I * c * v)⁻¹)) l₁ t ∧
      HasDerivAt (fun v => Complex.log (2 * c * (d + e * v) * ((c * d + Complex.I * e) * (1 + -1 * Complex.I * c * v))⁻¹)) l₂ t ∧
      (c ≠ 0 → d + e * t ≠ 0 → l₂ - l₁ = e * (d + e * t)⁻¹) := by
  have e1 : ∀ v : ℂ, 1 + -1 * Complex.I * c * v = 1 + -(Complex.I * c * v) := fun v => by ring
  simp only [e1] at h1 h2 ⊢
  have h0 := (one_sub_and_one_add_I_mul_ne_zero h).1
  have hk' : c * d + Complex.I * e ≠ 0 := fun h => hk (by
    linear_combination (c * d - Complex.I * e) * h + e ^ 2 * Complex.I_sq)
  exact ⟨hk', h0, _, _, ((hasDerivAt_two_div_one_sub_I_mul h h0).clog h1).congr_deriv (div_eq_inv_mul _ _),
    ((hasDerivAt_linear_ratio_arctan_log_argument h h0 hk').clog h2).congr_deriv (div_eq_inv_mul _ _), fun hc hd => arctan_linear_ln_derivative_sub_eq h hk' hc hd⟩

/-- Off the branch cuts of the arctangent. -/
theorem rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction.heads rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_arctan_of_deriv fun env hc t _ => by
      simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction] at hc
      read_rule at hc ⊢
      have c0 : env "c" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
      exact ⟨_, (hasDerivAt_id' t).const_mul (env "c"), by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule001PowerOfLinearInArctanOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨hA, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have e1 : 1 + env "e" * t * (env "d")⁻¹ = 1 + -(Complex.I * (Complex.I * (env "e" * t * (env "d")⁻¹))) := by
        linear_combination env "e" * t * (env "d")⁻¹ * Complex.I_sq
      have e2 : (Complex.I * (env "e" * t * (env "d")⁻¹)) ^ 2 = (env "c" * t) ^ 2 := by
        field_simp
        linear_combination env "e" ^ 2 * t ^ 2 * Complex.I_sq - t ^ 2 * hc.1
      have e3 : 1 + env "e" * t * (env "d")⁻¹ = (env "d" + env "e" * t) * (env "d")⁻¹ := by field_simp
      rw [e1]
      exact two_div_mem_slitPlane (by rwa [e2]) (e1 ▸ e3 ▸ mul_ne_zero x0 (inv_ne_zero d0))
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have hsq := Complex.slitPlane_ne_zero hcut
    have g3 : HasDerivAt (fun v => (PowerExtension.complexWithHeads E).pow (env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)) (env "p")) _ t :=
      L.hasDerivAt_pow_comp (((hasDerivAt_arctan_comp_of_mem_slitPlane hd hcut).const_mul (env "b")).const_add (env "a")) (.inr hP)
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

/-- Off the branch cuts of the arctangent and of the logarithm in the result. -/
theorem rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction.heads rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction.heads])
    (fun E _ => branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan_inv (by decide) (by decide)) fun env hc t hF => by
      simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => -(2 * env "e" * env "d" * ((env "d" + env "e" * v) ^ 2)⁻¹), hF.mono fun v hv => ?_⟩
      have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
      have h : env "d" + env "e" * v ≠ 0 := hv.1.2
      have h1 : 1 + env "e" * v * (env "d")⁻¹ = (env "d" + env "e" * v) * (env "d")⁻¹ := by field_simp
      have h2 : 1 + env "e" * v * (env "d")⁻¹ ≠ 0 := h1 ▸ mul_ne_zero h (inv_ne_zero d0)
      have hd : HasDerivAt (fun v => 1 + env "e" * v * (env "d")⁻¹) (env "e" * 1 * (env "d")⁻¹) v :=
        (((hasDerivAt_id' v).const_mul (env "e")).mul_const (env "d")⁻¹).const_add 1
      refine ⟨⟨d0, h2⟩, ((hd.fun_inv h2).const_mul 2).congr_deriv ?_, by simp [hc.2, d0, h]⟩
      rw [h1]
      field_simp) fun E _ env hc t ht hcut => by
    have L := InterpretationLaws.complexWithHeads E
    simp only [rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule002PowerOfLinearInArccotOverLinearReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨⟨⟨w0, hA⟩, hP⟩, x0⟩ := ht
    have e0 : env "e" ≠ 0 := hc.2
    have d0 : env "d" ≠ 0 := fun h => hc.2 (by simpa [h] using hc.1)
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

theorem rubi05_03_03Rule003LinearInArctanOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) rubi05_03_03Rule003LinearInArctanOverLinearReduction.x rubi05_03_03Rule003LinearInArctanOverLinearReduction.conditions rubi05_03_03Rule003LinearInArctanOverLinearReduction.body rubi05_03_03Rule003LinearInArctanOverLinearReduction.offCutComplex := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    imaginaryUnit_complex (by simp [rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads]) hE
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
  simp [rubi05_03_03Rule003LinearInArctanOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two] at hcs hF he
  obtain ⟨hcd, hc, -⟩ := hcs
  obtain ⟨hA, -⟩ := hF
  have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := hA.mono fun v h h1 =>
    one_add_sq_ne h (by linear_combination h1)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun v => by simp [DefinedWithPowers, evalWithPowers],
    (hasNonzeroDerivativeNear_one_add_mul_sq hc).congr fun v => by simp [evalWithPowers, K.pow_two]⟩
  refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
    (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
      (c := env "c" * env "d" + Complex.I * env "e")
      (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
      (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
  · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
        (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
      linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
        Complex.I_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
      (mul_ne_zero Complex.I_ne_zero hk') h1
  · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
      not_false_eq_true, Function.update_of_ne, String.reduceEq, Int.cast_ofNat,
      Int.cast_one, Int.cast_neg]
    ring_nf

/-- Off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule003LinearInArctanOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads rubi05_03_03Rule003LinearInArctanOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads, Heads.imaginaryUnit])
    rubi05_03_03Rule003LinearInArctanOverLinearReduction_branch_cuts_thin_complex fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads) (by simp [rubi05_03_03Rule003LinearInArctanOverLinearReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_03Rule003LinearInArctanOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule003LinearInArctanOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨hA, x0⟩ := ht
    obtain ⟨hk, c0, e0⟩ := hc
    have hsq := Complex.slitPlane_ne_zero hcut.1
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h1 : 2 * (1 + -1 * Complex.I * env "c" * t)⁻¹ ∈ Complex.slitPlane := by
      have e1 : 1 + -1 * Complex.I * env "c" * t = 1 + -(Complex.I * (env "c" * t)) := by ring
      rw [e1]
      exact two_div_mem_slitPlane hcut.1 (by have := (one_sub_and_one_add_I_mul_ne_zero h9).1; rwa [mul_assoc] at this)
    have h2 := hcut.2
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)) _ t :=
      ((hasDerivAt_arctan_comp_of_mem_slitPlane hd hcut.1).const_mul (env "b")).const_add (env "a")
    obtain ⟨k0, k1, l₁, l₂, k2, k3, k4⟩ := Section05_03_03.hasDerivAt_ln_two_linear_fractional_arguments h9 hk h1 h2
    have k6 := mul_ne_zero k0 k1
    replace k2 : HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln _) l₁ t := k2
    replace k3 : HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln _) l₂ t := k3
    have k5 : l₂ = l₁ + env "e" * (env "d" + env "e" * t)⁻¹ := by rw [← k4 c0 x0]; ring
    have hl1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + -1 * Complex.I * env "c" * t)⁻¹) := Complex.slitPlane_ne_zero h1
    have hl2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined _ := Complex.slitPlane_ne_zero h2
    refine ⟨_, fun n => if n = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => ?_,
      (((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹).fun_add ((g3.fun_mul k3).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · simp only [String.reduceEq, ite_true, ite_false]
      ring
    · tauto
    · tauto
    · simp only [String.reduceEq, ite_true, ite_false]
      rw [mul_pow, k5]
      field_simp
      ring

theorem rubi05_03_03Rule004LinearInArccotOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) rubi05_03_03Rule004LinearInArccotOverLinearReduction.x rubi05_03_03Rule004LinearInArccotOverLinearReduction.conditions rubi05_03_03Rule004LinearInArccotOverLinearReduction.body rubi05_03_03Rule004LinearInArccotOverLinearReduction.offCutComplex := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I ∧
    (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] :=
    imaginaryUnit_complex (by simp [rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads]) hE
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear (x := "x") fun env hcs t hF e he => ?_
  simp [rubi05_03_03Rule004LinearInArccotOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hcs hF he
  obtain ⟨hcd, hc, -⟩ := hcs
  obtain ⟨⟨hx, hA⟩, -⟩ := hF
  have hx0 : ∀ᶠ v in 𝓝 t, v ≠ 0 := hx.mono fun v h => h.elim And.right fun h =>
    right_ne_zero_of_mul (K.ne_zero _ _ h)
  have D : ∀ᶠ v in 𝓝 t, 1 + env "c" ^ 2 * v ^ 2 ≠ 0 := (hx0.and hA).mono fun v h h1 =>
    one_add_sq_ne h.2 (by have := h.1; field_simp; linear_combination h1)
  have h0 := D.mono fun v h => (one_sub_and_one_add_I_mul_ne_zero h).1
  have hk : env "c" * env "d" + Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" - Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  have hk' : env "c" * env "d" - Complex.I * env "e" ≠ 0 := fun h => hcd (by
    linear_combination (env "c" * env "d" + Complex.I * env "e") * h + env "e" ^ 2 * Complex.I_sq)
  rcases he with rfl | rfl | rfl
  · exact ⟨hx.mono fun v h => by simpa [DefinedWithPowers, evalWithPowers] using h,
    (hasNonzeroDerivativeNear_one_add_mul_inv_sq hc (hx0.mono fun v h => mul_ne_zero hc h)).congr fun v => by
      simp [evalWithPowers, K.pow_neg_one, K.pow_two]⟩
  · exact ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h],
    (HasNonzeroDerivativeNear.mul_inv_linear (a := 2) (b := 0) (c := 1) (d := -(Complex.I * env "c")) (by simp [hc])
      (h0.mono fun v h => by simpa only [neg_mul] using h)).congr fun v => by
        simp [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one]⟩
  refine ⟨h0.mono fun v h => by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hi.1, hi.2, h, hk],
    (HasNonzeroDerivativeNear.mul_inv_linear (a := 2 * env "c" * env "d") (b := 2 * env "c" * env "e")
      (c := env "c" * env "d" + Complex.I * env "e")
      (d := (env "c" * env "d" + Complex.I * env "e") * -(Complex.I * env "c")) (fun h => ?_)
      (h0.mono fun v h h1 => mul_ne_zero hk h (by linear_combination h1))).congr fun v => ?_⟩
  · have h1 : 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") *
        (Complex.I * (env "c" * env "d" - Complex.I * env "e")) = 0 := by
      linear_combination h - 2 * env "c" * (env "c" * env "d" + Complex.I * env "e") * env "e" *
        Complex.I_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hc) hk)
      (mul_ne_zero Complex.I_ne_zero hk') h1
  · simp only [evalWithPowers, evalArgumentsWithPowers, hi.1, K.pow_neg_one, Function.update_self, ne_eq,
      not_false_eq_true, Function.update_of_ne, String.reduceEq, Int.cast_ofNat,
      Int.cast_one, Int.cast_neg]
    ring_nf

/-- Off the branch cuts of the arctangent and of the logarithms in the result. -/
theorem rubi05_03_03Rule004LinearInArccotOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads rubi05_03_03Rule004LinearInArccotOverLinearReduction .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_several_integrals_at_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads, Heads.imaginaryUnit])
    rubi05_03_03Rule004LinearInArccotOverLinearReduction_branch_cuts_thin_complex fun E hE env hc t ht hcut => by
    obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads) (by simp [rubi05_03_03Rule004LinearInArccotOverLinearReduction.heads]) hE
    replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
    replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
    simp only [rubi05_03_03Rule004LinearInArccotOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralIntegralsReductionAt, rubi05_03_03Rule004LinearInArccotOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    simp only [hi] at hcut ⊢
    obtain ⟨⟨w0, hA⟩, x0⟩ := ht
    obtain ⟨hk, c0, e0⟩ := hc
    have hsq := one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero w0 (Complex.slitPlane_ne_zero hcut.1)
    have h9 : 1 + env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [← mul_pow]
    have h1 := hcut.2.1
    have h2 := hcut.2.2
    have hd : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have g3 : HasDerivAt (fun v => env "a" + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).arctan (env "c" * v)⁻¹) _ t :=
      (((hasDerivAt_arctan_inv hd w0 hcut.1).2).const_mul (env "b")).const_add (env "a")
    obtain ⟨k0, k1, l₁, l₂, k2, k3, k4⟩ := Section05_03_03.hasDerivAt_ln_two_linear_fractional_arguments h9 hk h1 h2
    have k6 := mul_ne_zero k0 k1
    replace k2 : HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln _) l₁ t := k2
    replace k3 : HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ln _) l₂ t := k3
    have k5 : l₂ = l₁ + env "e" * (env "d" + env "e" * t)⁻¹ := by rw [← k4 c0 x0]; ring
    have hl1 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined (2 * (1 + -1 * Complex.I * env "c" * t)⁻¹) := Complex.slitPlane_ne_zero h1
    have hl2 : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined _ := Complex.slitPlane_ne_zero h2
    refine ⟨_, fun n => if n = "I1" then -1 * env "b" * env "c" * (env "e")⁻¹ else env "b" * env "c" * (env "e")⁻¹, _, fun v z => ?_,
      (((g3.const_mul (-1)).fun_mul k2).mul_const (env "e")⁻¹).fun_add ((g3.fun_mul k3).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · simp only [String.reduceEq, ite_true, ite_false]
      ring
    · tauto
    · tauto
    · simp only [String.reduceEq, ite_true, ite_false]
      rw [mul_pow, k5]
      field_simp
      ring

end OSR.Rubi

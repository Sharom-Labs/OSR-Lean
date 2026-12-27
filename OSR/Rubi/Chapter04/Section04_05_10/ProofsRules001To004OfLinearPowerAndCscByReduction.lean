module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules001To004
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.ImaginaryLogarithmFactor
import OSR.Toolkit.LocallyConstantBases

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology

/-- RUBI 4.5.10 #1 with nonzero `fz`, off the cuts shared by `arctanh` and both logarithms. -/
def rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts : CalculusRule := { rubi04_05_10Rule001LinearPowerTimesCscReduction with
  id := "integration.rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts"
  conditions := rubi04_05_10Rule001LinearPowerTimesCscReduction.conditions ++ [.ne (.var "fz") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x")))))))]
  description := "RUBI 4.5.10 #1, off the logarithm and arctanh branch cuts" }

/-- The heads `rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

theorem rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.conditions rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex := by
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts] at hc
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReduction, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_05_10Rule001LinearPowerTimesCscReduction] at hc
  have f0 : env "f" ≠ 0 := by tauto
  have fz0 : env "fz" ≠ 0 := by tauto
  have k0 : env "f" * env "fz" ≠ 0 := mul_ne_zero f0 fz0
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (-Complex.I * (env "e" + env "k" * (Real.pi : ℂ))) (k := 1) one_ne_zero k0).congr
      fun v => by slope_values [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, one_mul, ← Complex.exp_add]; congr 2; ring
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (-Complex.I * (env "e" + env "k" * (Real.pi : ℂ))) (k := -1) (neg_ne_zero.mpr one_ne_zero) k0).congr
      fun v => by slope_values [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, ← Complex.exp_add]; congr 3; ring

/-- Instance: `c = 0`, `d = f = fz = k = m = 1`, `e = −π/2 − I`, at `x = 1`.
The exponential is `−I`, so both logarithm arguments have positive real part. -/
theorem rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex hE, ?_⟩⟩
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  change ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex) rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.result rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts.integrals
  refine (InterpretationLaws.complexWithHeads E).reduction_holds (derivative% rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReductionAwayFromBranchCuts] at hc hF1 ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF1
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReduction, AllIntegrandsDefined,
    assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  simp only [rubi04_05_10Rule001LinearPowerTimesCscReduction, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_05_10Rule001LinearPowerTimesCscReduction] at hc hF1 ⊢
  simp only [FieldInterpretation.withHeadInterpretation, eI.1, eI.2, true_and] at hF1 ⊢
  generalize env "c" + env "d" * x = u at *
  have hq : env "f" * env "fz" ≠ 0 := mul_ne_zero (by tauto) (by tauto)
  have heval : env "f" * (env "fz" * Complex.I) = (env "f" * env "fz") * Complex.I := by ring
  rw [heval] at hF1 ⊢
  generalize env "f" * env "fz" = q at hq hF1 ⊢
  let v := env "e" + env "k" * FieldInterpretation.complex.pi + q * Complex.I * x
  let z := Complex.exp (-Complex.I * v)
  have hz : FieldInterpretation.complex.exp (-(Complex.I * env "k" * FieldInterpretation.complex.pi)) *
      FieldInterpretation.complex.exp (-(Complex.I * env "e") + q * x) = z := by
    change Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    dsimp [z, v]
    congr 1
    linear_combination q * x * Complex.I_sq
  simp only [← mul_assoc, neg_one_mul, neg_mul, one_mul, hz] at hF1 ⊢
  have hp := hF1.1.1
  have hm := L.pow.defined_add_neg_one hp
  have hs : 1 + z ∈ Complex.slitPlane := hF1.2.1
  have ht : 1 + -z ∈ Complex.slitPlane := hF1.2.2
  have ha : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    ⟨hs, by simpa only [sub_eq_add_neg] using ht⟩
  have f0 : q * Complex.I ≠ 0 := mul_ne_zero hq Complex.I_ne_zero
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have hD := FunctionHasDerivativeAt.arctanh ic ha (rfl : z = z)
  have ⟨hl, hr, heq⟩ := InverseFunctionValueLaws.complex.arctanh_ln z ha
  refine ⟨⟨⟨hm, hr⟩, hm, hl⟩, ⟨⟨⟨⟨⟨hp, ha⟩, f0⟩, f0⟩, f0⟩, hD⟩, ?_⟩
  change _ = (PowerExtension.complexWithHeads E).pow u (env "m") * _
  change FieldInterpretation.complex.fn .arctanh z = _ at heq
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have w0 : 1 + -(z ^ 2) ≠ 0 := by
    rw [show 1 + -(z ^ 2) = (1 + z) * (1 + -z) by ring]
    exact mul_ne_zero (Complex.slitPlane_ne_zero hs) (Complex.slitPlane_ne_zero ht)
  have si : Complex.sin v = -(Complex.I / 2 * (1 + -(z ^ 2)) * z⁻¹) := by
    have h := sin_eq_one_sub_exp_sq_mul_exp_neg (-v)
    rw [Complex.sin_neg, mul_neg, ← neg_mul] at h
    rw [← neg_eq_iff_eq_neg]
    simpa only [Complex.exp_neg, neg_one_mul, z] using h
  have ce : FieldInterpretation.complex.fn .csc v = 2 * z * Complex.I * (1 + -(z ^ 2))⁻¹ := by
    change (FieldInterpretation.complex.withHeadInterpretation E).fn .csc v = _
    rw [L.fn.csc_eq]
    change (Complex.sin v)⁻¹ = _
    rw [si]
    field_simp [Complex.I_ne_zero, w0]
    rw [Complex.I_sq]
  rw [heq, ce]
  field_simp [f0, hq, Complex.I_ne_zero, w0]
  rw [← hz]
  ring_nf; rw [Complex.I_sq]; ring

/-- RUBI 4.5.10 #2, off the cuts shared by `arctanh` and both logarithms. -/
def rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts : CalculusRule := { rubi04_05_10Rule002LinearPowerTimesCscReduction with
  id := "integration.rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app2 .mul (.app1 .exp (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "k")) (.const .pi))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))))]
  description := "RUBI 4.5.10 #2, off the logarithm and arctanh branch cuts" }

/-- The heads `rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

theorem rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.conditions rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex := by
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts] at hc
  slope_values [rubi04_05_10Rule002LinearPowerTimesCscReduction] at hc
  have f0 : env "f" ≠ 0 := by tauto
  have k0 : Complex.I * env "f" ≠ 0 := mul_ne_zero Complex.I_ne_zero f0
  simp only [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (Complex.I * (env "e" + env "k" * (Real.pi : ℂ))) (k := 1) one_ne_zero k0).congr
      fun v => by slope_values [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, one_mul, ← Complex.exp_add]; congr 2; ring
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (Complex.I * (env "e" + env "k" * (Real.pi : ℂ))) (k := -1) (neg_ne_zero.mpr one_ne_zero) k0).congr
      fun v => by slope_values [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, ← Complex.exp_add]; congr 3; ring

/-- Instance: `c = 0`, `d = f = k = m = 1`, `e = −π/2 − 1`, at `x = 1`.
The exponential is `I`, so both logarithm arguments have positive real part. -/
theorem rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex hE, ?_⟩⟩
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  change ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex) rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.result rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts.integrals
  refine (InterpretationLaws.complexWithHeads E).reduction_holds (derivative% rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi04_05_10Rule002LinearPowerTimesCscReductionAwayFromBranchCuts] at hc hF1 ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF1
  simp only [rubi04_05_10Rule002LinearPowerTimesCscReduction, AllIntegrandsDefined,
    assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  slope_values [rubi04_05_10Rule002LinearPowerTimesCscReduction] at hc hF1 ⊢
  simp only [FieldInterpretation.withHeadInterpretation, eI.1, eI.2, true_and] at hF1 ⊢
  generalize env "c" + env "d" * x = u at *
  let v := env "e" + env "k" * FieldInterpretation.complex.pi + env "f" * x
  let z := Complex.exp (Complex.I * v)
  have hv : FieldInterpretation.complex.fn .csc (env "e" + env "k" * FieldInterpretation.complex.pi + env "f" * x) =
      FieldInterpretation.complex.fn .csc v := rfl
  have hz : FieldInterpretation.complex.exp (Complex.I * (env "k" * FieldInterpretation.complex.pi)) *
      FieldInterpretation.complex.exp (Complex.I * (env "e" + env "f" * x)) = z := by
    change Complex.exp _ * Complex.exp _ = _
    rw [← Complex.exp_add]
    dsimp [z, v]
    congr 1
    ring
  simp only [mul_assoc, neg_one_mul, neg_mul, one_mul, hz, hv] at hF1 ⊢
  have hp := hF1.1.1
  have hm := L.pow.defined_add_neg_one hp
  have hs : 1 + z ∈ Complex.slitPlane := hF1.2.1
  have ht : 1 + -z ∈ Complex.slitPlane := hF1.2.2
  have ha : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    ⟨hs, by simpa only [sub_eq_add_neg] using ht⟩
  have f0 : env "f" ≠ 0 := by tauto
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have hD := FunctionHasDerivativeAt.arctanh ic ha (rfl : z = z)
  have ⟨hl, hr, heq⟩ := InverseFunctionValueLaws.complex.arctanh_ln z ha
  refine ⟨⟨⟨hm, hr⟩, hm, hl⟩, ⟨⟨⟨⟨⟨hp, ha⟩, f0⟩, f0⟩, f0⟩, hD⟩, ?_⟩
  change _ = (PowerExtension.complexWithHeads E).pow u (env "m") * _
  change FieldInterpretation.complex.fn .arctanh z = _ at heq
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have w0 : 1 + -(z ^ 2) ≠ 0 := by
    rw [show 1 + -(z ^ 2) = (1 + z) * (1 + -z) by ring]
    exact mul_ne_zero (Complex.slitPlane_ne_zero hs) (Complex.slitPlane_ne_zero ht)
  have si : Complex.sin v = Complex.I / 2 * (1 + -(z ^ 2)) * z⁻¹ := by
    simpa only [Complex.exp_neg, neg_one_mul, z] using sin_eq_one_sub_exp_sq_mul_exp_neg v
  have ce : FieldInterpretation.complex.fn .csc v = -2 * z * Complex.I * (1 + -(z ^ 2))⁻¹ := by
    change (FieldInterpretation.complex.withHeadInterpretation E).fn .csc v = _
    rw [L.fn.csc_eq]
    change (Complex.sin v)⁻¹ = _
    rw [si]
    field_simp [Complex.I_ne_zero, w0]
    rw [Complex.I_sq]; ring
  rw [heq, ce]
  field_simp [f0, w0]
  rw [← hz]
  ring

/-- RUBI 4.5.10 #3 with nonzero `fz`, off the cuts shared by `arctanh` and both logarithms. -/
def rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts : CalculusRule := { rubi04_05_10Rule003LinearPowerTimesCscReduction with
  id := "integration.rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts"
  conditions := rubi04_05_10Rule003LinearPowerTimesCscReduction.conditions ++ [.ne (.var "fz") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "e")) (.app2 .mul (.app2 .mul (.var "f") (.var "fz")) (.var "x"))))))]
  description := "RUBI 4.5.10 #3, off the logarithm and arctanh branch cuts" }

/-- The heads `rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

theorem rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.conditions rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex := by
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts] at hc
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReduction, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_05_10Rule003LinearPowerTimesCscReduction] at hc
  have f0 : env "f" ≠ 0 := by tauto
  have fz0 : env "fz" ≠ 0 := by tauto
  have k0 : env "f" * env "fz" ≠ 0 := mul_ne_zero f0 fz0
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (-Complex.I * env "e") (k := 1) one_ne_zero k0).congr
      fun v => by slope_values [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, one_mul]; congr 2; ring
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (-Complex.I * env "e") (k := -1) (neg_ne_zero.mpr one_ne_zero) k0).congr
      fun v => by slope_values [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1]; congr 3; ring

/-- Instance: `c = 0`, `d = f = fz = m = 1`, `e = π/2 − I`, at `x = 1`.
The exponential is `−I`, so both logarithm arguments have positive real part. -/
theorem rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex hE, ?_⟩⟩
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  change ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex) rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.result rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts.integrals
  refine (InterpretationLaws.complexWithHeads E).reduction_holds (derivative% rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReductionAwayFromBranchCuts] at hc hF1 ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF1
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReduction, AllIntegrandsDefined,
    assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  simp only [rubi04_05_10Rule003LinearPowerTimesCscReduction, List.cons_append, List.nil_append] at hc
  slope_values [rubi04_05_10Rule003LinearPowerTimesCscReduction] at hc hF1 ⊢
  simp only [FieldInterpretation.withHeadInterpretation, eI.1, eI.2, true_and] at hF1 ⊢
  generalize env "c" + env "d" * x = u at *
  generalize env "e" = e at *
  have hq : env "f" * env "fz" ≠ 0 := mul_ne_zero (by tauto) (by tauto)
  have heval : env "f" * (env "fz" * Complex.I) = (env "f" * env "fz") * Complex.I := by ring
  rw [heval] at hF1 ⊢
  generalize env "f" * env "fz" = q at hq hF1 ⊢
  let v := e + q * Complex.I * x
  let z := Complex.exp (-Complex.I * v)
  have hh : -Complex.I * e + q * x = -Complex.I * v := by
    dsimp [v]
    linear_combination q * x * Complex.I_sq
  simp only [neg_one_mul, hh] at hF1 ⊢
  have hp := hF1.1.1
  have hm := L.pow.defined_add_neg_one hp
  have hs : 1 + z ∈ Complex.slitPlane := hF1.2.1
  have ht : 1 + -z ∈ Complex.slitPlane := hF1.2.2
  have ha : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    ⟨hs, by simpa only [sub_eq_add_neg] using ht⟩
  have f0 : q * Complex.I ≠ 0 := mul_ne_zero hq Complex.I_ne_zero
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have hD := FunctionHasDerivativeAt.arctanh ic ha (rfl : z = z)
  have ⟨hl, hr, heq⟩ := InverseFunctionValueLaws.complex.arctanh_ln z ha
  refine ⟨⟨⟨hm, hr⟩, hm, hl⟩, ⟨⟨⟨⟨⟨hp, ha⟩, f0⟩, f0⟩, f0⟩, hD⟩, ?_⟩
  change _ = (PowerExtension.complexWithHeads E).pow u (env "m") * _
  change FieldInterpretation.complex.fn .arctanh z = _ at heq
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have w0 : 1 + -(z ^ 2) ≠ 0 := by
    rw [show 1 + -(z ^ 2) = (1 + z) * (1 + -z) by ring]
    exact mul_ne_zero (Complex.slitPlane_ne_zero hs) (Complex.slitPlane_ne_zero ht)
  have si : Complex.sin v = -(Complex.I / 2 * (1 + -(z ^ 2)) * z⁻¹) := by
    have h := sin_eq_one_sub_exp_sq_mul_exp_neg (-v)
    rw [Complex.sin_neg, mul_neg, ← neg_mul] at h
    rw [← neg_eq_iff_eq_neg]
    simpa only [Complex.exp_neg, neg_one_mul, z] using h
  have ce : FieldInterpretation.complex.fn .csc v = 2 * z * Complex.I * (1 + -(z ^ 2))⁻¹ := by
    change (FieldInterpretation.complex.withHeadInterpretation E).fn .csc v = _
    rw [L.fn.csc_eq]
    change (Complex.sin v)⁻¹ = _
    rw [si]
    field_simp [Complex.I_ne_zero, w0]
    rw [Complex.I_sq]
  have hz : FieldInterpretation.complex.exp (-Complex.I * v) = z := rfl
  rw [hz, heq, ce]
  field_simp [f0, hq, Complex.I_ne_zero, w0]
  ring_nf; rw [Complex.I_sq]; ring

/-- RUBI 4.5.10 #4, off the branch cuts shared by `arctanh` and the two logarithms. -/
def rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts : CalculusRule := { rubi04_05_10Rule004LinearPowerTimesCscReduction with
  id := "integration.rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts"
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))),
    (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))))]
  description := "RUBI 4.5.10 #4, off the logarithm and arctanh branch cuts" }

/-- The heads `rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts` uses, with their registered meanings. -/
noncomputable def rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

theorem rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex {E : HeadInterpretation ℂ} (hE : E.Admits HeadSemantics.complex rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.conditions rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex := by
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts] at hc
  slope_values [rubi04_05_10Rule004LinearPowerTimesCscReduction] at hc
  have f0 : env "f" ≠ 0 := by tauto
  have k0 : Complex.I * env "f" ≠ 0 := mul_ne_zero Complex.I_ne_zero f0
  simp only [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (Complex.I * env "e") (k := 1) one_ne_zero k0).congr
      fun v => by slope_values [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1, one_mul]; congr 2; ring
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts]; simp [FieldInterpretation.withHeadInterpretation, eI], ?_⟩
    exact (hasNonzeroDerivativeNear_exp t 1 (Complex.I * env "e") (k := -1) (neg_ne_zero.mpr one_ne_zero) k0).congr
      fun v => by slope_values [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts]; simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, eI.1]; congr 3; ring

/-- Instance: `c = 0`, `d = f = m = 1`, `e = π/2 − 1`, at `x = 1`.
The exponential is `I`, so both logarithm arguments have positive real part. -/
theorem rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads, Heads.imaginaryUnit], fun E hE => ⟨rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts_branch_cuts_thin_complex hE, ?_⟩⟩
  have eI := imaginaryUnit_complex (l := rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads) (by simp [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.heads]) hE
  change ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.body rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.offCutComplex) rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.result rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts.integrals
  refine (InterpretationLaws.complexWithHeads E).reduction_holds (derivative% rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts) rfl (by decide) fun env hc x hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hF1 := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi04_05_10Rule004LinearPowerTimesCscReductionAwayFromBranchCuts] at hc hF1 ⊢
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF1
  simp only [rubi04_05_10Rule004LinearPowerTimesCscReduction, AllIntegrandsDefined,
    assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  slope_values [rubi04_05_10Rule004LinearPowerTimesCscReduction] at hc hF1 ⊢
  simp only [FieldInterpretation.withHeadInterpretation, eI.1, eI.2, true_and] at hF1 ⊢
  generalize env "c" + env "d" * x = u at *
  generalize env "e" + env "f" * x = v at *
  let z := Complex.exp (Complex.I * v)
  have hp := hF1.1.1
  have hm := L.pow.defined_add_neg_one hp
  have hs : 1 + z ∈ Complex.slitPlane := hF1.2.1
  have ht : 1 + -z ∈ Complex.slitPlane := by
    rw [← neg_one_mul]
    exact hF1.2.2
  have ha : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh z :=
    ⟨hs, by simpa only [sub_eq_add_neg] using ht⟩
  have f0 : env "f" ≠ 0 := by tauto
  have ic := InverseFunctionDerivativeLaws.complex_with_heads E
  have hD := FunctionHasDerivativeAt.arctanh ic ha (rfl : z = z)
  have ⟨hl, hr, heq⟩ := InverseFunctionValueLaws.complex.arctanh_ln z ha
  simp only [neg_one_mul]
  refine ⟨⟨⟨hm, hr⟩, hm, hl⟩, ⟨⟨⟨⟨⟨hp, ha⟩, f0⟩, f0⟩, f0⟩, hD⟩, ?_⟩
  change _ = (PowerExtension.complexWithHeads E).pow u (env "m") * _
  change FieldInterpretation.complex.fn .arctanh z = _ at heq
  have z0 : z ≠ 0 := Complex.exp_ne_zero _
  have w0 : 1 + -(z ^ 2) ≠ 0 := by
    rw [show 1 + -(z ^ 2) = (1 + z) * (1 + -z) by ring]
    exact mul_ne_zero (Complex.slitPlane_ne_zero hs) (Complex.slitPlane_ne_zero ht)
  have si : Complex.sin v = Complex.I / 2 * (1 + -(z ^ 2)) * z⁻¹ := by
    simpa only [Complex.exp_neg, neg_one_mul, z] using sin_eq_one_sub_exp_sq_mul_exp_neg v
  have ce : FieldInterpretation.complex.fn .csc v = -2 * z * Complex.I * (1 + -(z ^ 2))⁻¹ := by
    change (FieldInterpretation.complex.withHeadInterpretation E).fn .csc v = _
    rw [L.fn.csc_eq]
    change (Complex.sin v)⁻¹ = _
    rw [si]
    field_simp [Complex.I_ne_zero, w0]
    rw [Complex.I_sq]; ring
  have hz : FieldInterpretation.complex.exp (Complex.I * v) = z := rfl
  rw [hz, heq, ce]
  field_simp [f0, w0]
  ring

end OSR.Rubi

end

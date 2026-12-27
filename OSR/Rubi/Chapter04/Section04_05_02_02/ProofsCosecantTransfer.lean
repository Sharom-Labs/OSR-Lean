module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric

@[expose] public section

/-! # Cosecant powers transferred to affine functions of sine -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Transfer the affine bases, keeping the phase in the locally constant quotient. -/
def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts"
    result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.pow (.app2 .mul (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.var "n"))) (.int (-1)))) (.var "I1"))
    offCutComplex := [(.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))] }

def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p")), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n")), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ rfl (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have hd := hF.1.1.1
  have hs := L.fn.csc_ne _ hd
  have hderiv := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hg0 : g ≠ 0 := by tauto
  have hG0 : g * I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact mul_ne_zero hg0 (inv_ne_zero hs)
  obtain ⟨hG, hC, hD⟩ := hz
  have hA := hF.1.2.2
  have hA0 := L.pow.ne_zero _ _ hA
  have hB0 : b + a * I.sin (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq] at hA0
    rw [show b + a * I.sin (e + f * x) = (a + b * (I.sin (e + f * x))⁻¹) * I.sin (e + f * x) by rw [add_mul, mul_assoc b, inv_mul_cancel₀ hs, mul_one, add_comm]]
    exact mul_ne_zero hA0 hs
  have hB : P.powDefined (b + a * I.sin (e + f * x)) m := by
    obtain ⟨j, hj⟩ := hc.2.2.1
    rw [hj]
    exact L.pow.int_defined _ _ hB0
  have hC0 := L.pow.ne_zero _ _ hC
  have hD0 := L.pow.ne_zero _ _ hD
  have hp : m + n + p = 0 := hc.2.1
  refine ⟨⟨hB, hD⟩, by grind, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = t at hs hG0 hA0 hC0 hB0 hD0 ⊢
    rw [show a + b * t⁻¹ = (b + a * t) * t⁻¹ by field_simp; ring,
      show c + d * t⁻¹ = (d + c * t) * t⁻¹ by field_simp; ring]
    generalize I.cos (e + f * x) = u
    generalize hB' : b + a * t = B at hB0 ⊢
    generalize hD' : d + c * t = D at hD0 ⊢
    field_simp
    rw [← hB', ← hD']
    linear_combination -f * u * (b + a * t) * (d + c * t) * hp
  · have hBn := L.pow_ne hB
    have hDn := L.pow_ne hD
    exact inv_mul_cancel_right₀ (mul_ne_zero hBn hDn) _

private theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  simp only [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc
  have hC := hF.mono fun v hv => by
    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hv
    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hv
    exact hv.1.1.1
  have hV := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "e") (b := env "f") (by tauto) hC
  have hS := hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)
  rcases he with rfl | rfl | rfl
  · refine ⟨hC.mono fun v hv => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]; exact hv, ?_⟩
    exact (hV.const_mul (c := env "g") (by tauto)).congr fun v => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨hC.mono fun v hv => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]; exact hv, ?_⟩
    exact ((hV.const_mul (c := env "d") (by tauto)).const_add (env "c")).congr fun v => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts], ?_⟩
    exact ((hS.const_mul (c := env "c") (by tauto)).const_add (env "d")).congr fun v => by slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`, `m = 1`, `n = 1/2`, and `p = −3/2`. -/
theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin (Or.inl rfl)
    fun E => rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]))

/-- Keep the printed quotient, off the branch cuts of its powered bases. -/
def rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))] }

def rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body F'
      [((.app2 .mul (.var "g") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))), (.var "p")), ((.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m")), ((.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .csc (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n")), ((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "m")), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.var "n"))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions F' rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.result rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.integrals := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ rfl (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc hF hz ⊢
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  have hd := hF.1.1.1
  have hs := L.fn.csc_ne _ hd
  have hderiv := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hg0 : g ≠ 0 := by tauto
  have hG0 : g * I.fn .csc (e + f * x) ≠ 0 := by rw [L.fn.csc_eq]; exact mul_ne_zero hg0 (inv_ne_zero hs)
  obtain ⟨hG, hA, hC, hB, hD⟩ := hz
  have hA0 := L.pow.ne_zero _ _ hA
  have hB0 := L.pow.ne_zero _ _ hB
  have hC0 := L.pow.ne_zero _ _ hC
  have hD0 := L.pow.ne_zero _ _ hD
  have hp : m + n + p = 0 := hc.2.1
  refine ⟨⟨hB, hD⟩, by grind, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = t at hs hG0 hA0 hC0 hB0 hD0 ⊢
    rw [show a + b * t⁻¹ = (b + a * t) * t⁻¹ by field_simp; ring,
      show c + d * t⁻¹ = (d + c * t) * t⁻¹ by field_simp; ring]
    generalize I.cos (e + f * x) = u
    generalize hB' : b + a * t = B at hB0 ⊢
    generalize hD' : d + c * t = D at hD0 ⊢
    field_simp
    rw [← hB', ← hD']
    linear_combination -f * u * (b + a * t) * (d + c * t) * hp
  · have hBn := L.pow_ne hB
    have hDn := L.pow_ne hD
    exact inv_mul_cancel_right₀ (mul_ne_zero hBn hDn) _

private theorem rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  simp only [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc
  have hC := hF.mono fun v hv => by
    slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hv
    slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hv
    exact hv.1.1.1
  have hV := hasNonzeroDerivativeNear_cosecant (E := E) (a := env "e") (b := env "f") (by tauto) hC
  have hS := hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)
  rcases he with rfl | rfl | rfl | rfl | rfl
  · refine ⟨hC.mono fun v hv => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]; exact hv, ?_⟩
    exact (hV.const_mul (c := env "g") (by tauto)).congr fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨hC.mono fun v hv => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]; exact hv, ?_⟩
    exact ((hV.const_mul (c := env "b") (by tauto)).const_add (env "a")).congr fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨hC.mono fun v hv => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]; exact hv, ?_⟩
    exact ((hV.const_mul (c := env "d") (by tauto)).const_add (env "c")).congr fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts], ?_⟩
    exact ((hS.const_mul (c := env "a") (by tauto)).const_add (env "b")).congr fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]
  · refine ⟨.of_forall fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts], ?_⟩
    exact ((hS.const_mul (c := env "c") (by tauto)).const_add (env "d")).congr fun v => by slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`, `m = n = 1/2`, and `p = −1`. -/
theorem rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_complex : rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads]) rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin (Or.inl rfl)
    fun E => rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]))

end OSR.Rubi

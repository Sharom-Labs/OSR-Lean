module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_05_02_02.StatedRules001To044
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRule
import OSR.Toolkit.ThreeHalves

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.2.2 #44: rewriting as the same integral. -/
theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.conditions
      rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.body rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.result
      rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_real : rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_complex : rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_02_02Rule044CscPowerTimesTwoPowersOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem half_integer_not_integer {m : ℝ} (h : ∃ j : ℤ, m + -2⁻¹ = j) (k : ℤ) : m ≠ k := by
  intro hm
  obtain ⟨j, hj⟩ := h
  apply three_half_ne_int (K := ℝ) (k - j + 1)
  push_cast
  rw [hm] at hj
  linarith

/-- Real half-integral powers of the two transferred bases, with the sine sign retained in the integer power. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm"
    result := .var "I1"
    integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))
      (.pow (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "p"))
        (.pow (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "m") (.var "n")))) (.int (-1))))]
    description := "Real cosecant rewriting with absolute radicands and the integer sine power" }

/-- Instance: `a = d = 2`, `b = c = f = 1`, `e = π/2 − 1`, `x = 1`,
`m = n = 1/2`, and `p = −2`. Both original and transferred linear bases are `3`. -/
theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul,
    neg_one_mul, zero_add, add_zero, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or, forall_true_left] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  have hs := L.fn.csc_ne _ hF.1.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  obtain ⟨_, hm, hn, hp, _⟩ := hc
  have hA : 0 < a + b * s⁻¹ := hF.1.2.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hm k hk
  have hC : 0 < c + d * s⁻¹ := hF.2.2.resolve_right fun ⟨_, k, hk⟩ => half_integer_not_integer hn k hk
  have hBs : |b + a * s| = (a + b * s⁻¹) * |s| := by
    rw [show b + a * s = (a + b * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hA]
  have hDs : |d + c * s| = (c + d * s⁻¹) * |s| := by
    rw [show d + c * s = (c + d * s⁻¹) * s by field_simp; ring, abs_mul, abs_of_pos hC]
  have hs' := abs_pos.2 hs
  have hsp : PowerExtension.real.powDefined s p := .inr ⟨hs, hp⟩
  have hsmn : PowerExtension.real.powDefined |s| (m + n) := .inl hs'
  refine ⟨⟨⟨.inl ?_, .inl ?_⟩, ⟨hsp, hsmn⟩, ?_⟩, ?_⟩
  · rw [hBs]; exact mul_pos hA hs'
  · rw [hDs]; exact mul_pos hC hs'
  · obtain ⟨j, rfl⟩ := hp
    exact ⟨by rw [PowerExtension.real_pow_int]; exact zpow_ne_zero _ hs,
      (Real.rpow_pos_of_pos hs' _).ne'⟩
  · change |b + a * s| ^ m * |d + c * s| ^ n * (s ^ p * |s| ^ (m + n))⁻¹ =
      (s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n
    obtain ⟨j, rfl⟩ := hp
    rw [Real.rpow_intCast, Real.rpow_intCast, inv_zpow, hBs, hDs,
      Real.mul_rpow hA.le hs'.le, Real.mul_rpow hC.le hs'.le, Real.rpow_add hs']
    have h1 := (Real.rpow_pos_of_pos hs' m).ne'
    have h2 := (Real.rpow_pos_of_pos hs' n).ne'
    field_simp

private theorem half_power_factors {E : HeadInterpretation ℂ} {u m : ℂ} {j : ℤ}
    (hm : m = 2⁻¹ + (j : ℂ)) (h : (PowerExtension.complexWithHeads E).powDefined u m) :
    (FieldInterpretation.complex.withHeadInterpretation E).rootDefined u 2 ∧ u ≠ 0 ∧
      (PowerExtension.complexWithHeads E).pow u m =
        (FieldInterpretation.complex.withHeadInterpretation E).root u 2 * u ^ j := by
  let L := InterpretationLaws.complexWithHeads E
  have hu := L.pow.ne_zero _ _ h
  rw [hm] at h ⊢
  have hh := (L.powDefined_add_int_iff j).1 h
  refine ⟨L.root_of_half _ _ 1 hh (by norm_num), hu, ?_⟩
  rw [L.pow.pow_add_int _ _ _ hu, L.pow_half _ hu]

/-- Complex cosecant rewriting off both transferred radicals' cuts. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant rewriting off both new square-root cuts" }

/-- The rewriting uses no additional heads. -/
def rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.conditions rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), .var "m"), ((.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), .var "n")]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.conditions F' rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.result rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  obtain ⟨_, ⟨j, hj⟩, ⟨k, hk⟩, ⟨l, hl⟩, _⟩ := hc
  have hj' : m = 2⁻¹ + (j : ℂ) := by linear_combination hj
  have hk' : n = 2⁻¹ + (k : ℂ) := by linear_combination hk
  have hi : m + n + p = ((j + k + l + 1 : ℤ) : ℂ) := by
    rw [hj', hk', hl]
    push_cast
    ring
  have hd := hF.1.1.1
  have hderiv := FunctionHasDerivativeAt.csc L.fn hd rfl
  have hs := L.fn.csc_ne _ hd
  obtain ⟨hA, hAn, hAE⟩ := half_power_factors hj' hF.1.2.2
  obtain ⟨hC, hCn, hCE⟩ := half_power_factors hk' hF.2.2
  obtain ⟨hB, hBn, hBE⟩ := half_power_factors hj' hz.1
  obtain ⟨hD, hDn, hDE⟩ := half_power_factors hk' hz.2
  have hsi : P.powDefined (I.sin (e + f * x)) (m + n + p) := by
    rw [hi]
    exact L.pow.int_defined _ _ hs
  refine ⟨⟨hz, hsi, ?_⟩,
    ⟨⟨⟨hDn, hD⟩, ⟨hd, hAn, hderiv⟩, hA⟩, ⟨hBn, hB⟩, ⟨hd, hCn, hderiv⟩, hC⟩, ?_, ?_⟩
  · rw [hi, L.pow.pow_int]
    exact zpow_ne_zero _ hs
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize I.sin (e + f * x) = s at hs hBn hDn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring,
      show c + d * s⁻¹ = (d + c * s) * s⁻¹ by field_simp; ring]
    generalize I.cos (e + f * x) = w
    generalize hW : b + a * s = W at hBn ⊢
    generalize hZ : d + c * s = Z at hDn ⊢
    field_simp
    rw [← hW, ← hZ]
    ring
  · rw [hBE, hDE, hAE, hCE, hi, hl, L.pow.pow_int, L.pow.pow_int, L.fn.csc_eq, inv_zpow]
    have hDr := L.root_ne_zero hD hDn
    have hBr := L.root_ne_zero hB hBn
    have hCr := L.root_ne_zero hC hCn
    have hDsq := L.root_sq _ hD
    have hCsq := L.root_sq _ hC
    rw [L.fn.csc_eq] at hCr hCsq
    generalize I.sin (e + f * x) = s at hs hDr hBr hCr hDsq hCsq ⊢
    generalize I.root (a + b * s⁻¹) 2 = A at *
    generalize I.root (c + d * s⁻¹) 2 = C at hCr hCsq ⊢
    generalize I.root (b + a * s) 2 = B at hBr ⊢
    generalize I.root (d + c * s) 2 = D at hDr hDsq ⊢
    have hfactorA : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
    have hfactorC : d + c * s = (c + d * s⁻¹) * s := by field_simp; ring
    rw [hfactorA, hfactorC, mul_zpow, mul_zpow, zpow_add₀ hs, zpow_add₀ hs, zpow_add₀ hs,
      zpow_one]
    have hR : D ^ 2 = C ^ 2 * s := by rw [hDsq, hCsq, hfactorC]
    generalize (a + b * s⁻¹) ^ j = U
    generalize (c + d * s⁻¹) ^ k = V
    field_simp
    linear_combination A * U * V * hR

theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc
  simp only [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  have hs := hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f") (by tauto)
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts],
      ((hs.const_mul (c := env "a") (by tauto)).const_add (env "b")).congr fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]⟩
  · exact ⟨.of_forall fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts],
      ((hs.const_mul (c := env "c") (by tauto)).const_add (env "d")).congr fun _ => by slope_values [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = d = 2`, `b = c = f = 1`, `e = π/2 − 1`, `x = 1`,
`m = n = 1/2`, and `p = −2`. Both new bases are `3`. -/
theorem rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_02_02Rule042CscPowerTimesTwoPowersOfLinearInCscRewritingAwayFromBranchCuts]))

/-- Transfer the two affine bases by multiplying by `|s|`, retaining a sign in the constant factor. -/
private theorem real_cosecant_transfer {a b c d g m n p s σ : ℝ} (hs : s ≠ 0)
    (hσ : |s| = σ * s) (hmnp : m + n + p = 0)
    (hG : PowerExtension.real.powDefined (g * s⁻¹) p)
    (hA : PowerExtension.real.powDefined (a + b * s⁻¹) m)
    (hC : PowerExtension.real.powDefined (c + d * s⁻¹) n) :
    PowerExtension.real.powDefined (σ * (b + a * s)) m ∧
    PowerExtension.real.powDefined (σ * (d + c * s)) n ∧
    PowerExtension.real.powDefined (σ * g) p ∧
    (σ * g) ^ p * ((σ * (b + a * s)) ^ m * (σ * (d + c * s)) ^ n) =
      (g * s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n := by
  have hpos := abs_pos.2 hs
  have hAe : σ * (b + a * s) = |s| * (a + b * s⁻¹) := by rw [hσ]; field_simp; ring
  have hCe : σ * (d + c * s) = |s| * (c + d * s⁻¹) := by rw [hσ]; field_simp; ring
  have hGe : σ * g = |s| * (g * s⁻¹) := by rw [hσ]; field_simp
  obtain ⟨hAd, hAv⟩ := RealRule.mul_rpow (.inl hpos) hA
  obtain ⟨hCd, hCv⟩ := RealRule.mul_rpow (.inl hpos) hC
  obtain ⟨hGd, hGv⟩ := RealRule.mul_rpow (.inl hpos) hG
  refine ⟨hAe ▸ hAd, hCe ▸ hCd, hGe ▸ hGd, ?_⟩
  rw [hAe, hCe, hGe, hAv, hCv, hGv]
  have h1 : |s| ^ m * |s| ^ n * |s| ^ p = 1 := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos, hmnp, Real.rpow_zero]
  linear_combination ((g * s⁻¹) ^ p * (a + b * s⁻¹) ^ m * (c + d * s⁻¹) ^ n) * h1

/-- Real transfer by a positive scale, even on intervals where the sine is negative. -/
def rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm : CalculusRule :=
  { rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm"
    result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.var "g")) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))]
    description := "Real cosecant rewriting with sign-adjusted sine bases" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`,
`m = 1`, `n = 1/2`, and `p = −3/2`. All three original bases are positive. -/
theorem rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real : rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  have source_sine : ∀ x : ℝ, TermIsDefined FieldInterpretation.real PowerExtension.real
      (Function.update env "x" x) rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting.body →
      FieldInterpretation.real.sin (env "e" + env "f" * x) ≠ 0 := by
    intro x hF
    slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hF
    exact L.fn.csc_ne _ hF.1.1.1
  let S := fun x : ℝ => FieldInterpretation.real.sin (env "e" + env "f" * x)
  have hs : S t ≠ 0 := source_sine t hT
  have hS : ContinuousAt S t := (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
  refine ⟨PowerExtension.real.pow (|S t| / S t * env "g") (env "p"), ?_⟩
  filter_upwards [hS.eventually (eventually_abs_eq_sign_mul hs)] with x hx hF
  have hxs := hx.1
  have hxv : |S x| * (S x)⁻¹ = |S t| / S t := by rw [hx.2]; field_simp
  simp only [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule040CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, L.pow.pow_neg_one,
    real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    Int.reduceLT, zpow_neg_one, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    and_true, true_and, forall_true_left] at hF ⊢
  rw [L.fn.csc_eq] at hF ⊢
  change |FieldInterpretation.real.sin (env "e" + env "f" * x)| * _ = _ at hxv
  rw [hxv]
  obtain ⟨hA, hC, hG, hV⟩ := real_cosecant_transfer hxs hx.2 hc.2.1 hF.1.1.2 hF.1.2.2 hF.2.2
  exact ⟨⟨⟨hxs, hA⟩, hxs, hC⟩, ⟨hxs, hG⟩, rfl, hV⟩

/-- Real transfer by a positive scale, even on intervals where the sine is negative. -/
def rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm : CalculusRule :=
  { rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting with
    id := "integration.rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm"
    result := .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.var "g")) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "m"))
      (.pow (.app2 .mul (.app2 .mul (.app1 .abs (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int (-1)))) (.app2 .add (.var "d") (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.var "n")))]
    description := "Real cosecant rewriting with sign-adjusted sine bases" }

/-- Instance: `a = d = 2`, `b = c = f = g = 1`, `e = π/2 − 1`, `x = 1`,
`m = 1/2`, `n = 1/2`, and `p = −1`. All three original bases are positive. -/
theorem rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm_holds_real : rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t hT => ?_
  have source_sine : ∀ x : ℝ, TermIsDefined FieldInterpretation.real PowerExtension.real
      (Function.update env "x" x) rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting.body →
      FieldInterpretation.real.sin (env "e" + env "f" * x) ≠ 0 := by
    intro x hF
    slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hF
    exact L.fn.csc_ne _ hF.1.1.1
  let S := fun x : ℝ => FieldInterpretation.real.sin (env "e" + env "f" * x)
  have hs : S t ≠ 0 := source_sine t hT
  have hS : ContinuousAt S t := (Real.continuous_sin.comp (continuous_const.add (continuous_const.mul continuous_id))).continuousAt
  refine ⟨PowerExtension.real.pow (|S t| / S t * env "g") (env "p"), ?_⟩
  filter_upwards [hS.eventually (eventually_abs_eq_sign_mul hs)] with x hx hF
  have hxs := hx.1
  have hxv : |S x| * (S x)⁻¹ = |S t| / S t := by rw [hx.2]; field_simp
  simp only [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewritingSignAdjustedForm] at hc hF ⊢
  slope_values [rubi04_05_02_02Rule041CscPowerTimesTwoPowersOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false, L.pow.pow_neg_one,
    real_interpretation_abs_eq, real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one,
    Int.reduceLT, zpow_neg_one, Expr.closed, Bool.and_false, Bool.false_eq_true, false_and, false_or,
    and_true, true_and, forall_true_left] at hF ⊢
  rw [L.fn.csc_eq] at hF ⊢
  change |FieldInterpretation.real.sin (env "e" + env "f" * x)| * _ = _ at hxv
  rw [hxv]
  obtain ⟨hA, hC, hG, hV⟩ := real_cosecant_transfer hxs hx.2 hc.2.1 hF.1.1.2 hF.1.2.2 hF.2.2
  exact ⟨⟨⟨hxs, hA⟩, hxs, hC⟩, ⟨hxs, hG⟩, rfl, hV⟩

end OSR.Rubi

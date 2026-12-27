module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_07.StatedOffCutSums
public import OSR.Toolkit.LocallyConstantBases
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSums
import OSR.Toolkit.Nonconstant

@[expose] public section

/-! # Rubi section 4.1.7: a power of a + b (c sin(e + f x) + d cos(e + f x))^2, off the branch cut -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.conditions rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.body F' [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.app2 .mul (.var "c") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .mul (.var "d") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2))) (.pow (.var "a") (.int (-1))))), (.var "p"))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.conditions F' rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.result rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨-, a0, b0, f0⟩ := hc
  have hX : a + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 = a * (1 + b * (c * I.sin (e + f * x) + d * I.cos (e + f * x)) ^ 2 * a⁻¹) := by field_simp
  have X0 := L.pow.ne_zero _ _ hF
  have Y0 := L.pow.ne_zero _ _ hz
  refine ⟨⟨a0, hz⟩, ⟨⟨X0, hF⟩, ⟨a0, Y0⟩, hz⟩, ?_, inv_mul_cancel_right₀ (L.alg.ne_zero _ _ hz) _⟩
  rw [hX, mul_inv]
  ring

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.conditions rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.body rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.offCutComplex := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
  slope_values [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts] at hc hF
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨κ, hκ⟩ := IsAlgClosed.exists_pow_nat_eq (env "b" * (env "a")⁻¹) two_pos
  have κ0 : κ ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (show env "b" ≠ 0 by tauto) (inv_ne_zero (show env "a" ≠ 0 by tauto)) (by rw [← hκ]; ring)
  have hw := (hasNonzeroDerivativeNear_cosine_add_sine (E := E) (t := t) (b := 0) (d := env "e") (show env "d" ≠ 0 ∨ env "c" ≠ 0 by tauto) (show env "f" ≠ 0 by tauto)).const_mul κ0
  exact ⟨.of_forall fun v => by slope_values [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts]; tauto,
    (HasNonzeroDerivativeNear.one_add_sq (.of_forall fun v => by
      show DifferentiableAt ℂ (fun v => κ * (0 + env "d" * Complex.cos (env "e" + env "f" * v) + env "c" * Complex.sin (env "e" + env "f" * v))) v
      fun_prop) (hw.not_const _)).congr fun v => by
      slope_values [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts]
      linear_combination (-1 * (env "c" * (FieldInterpretation.complex.withHeadInterpretation E).sin (env "e" + env "f" * v) + env "d" * (FieldInterpretation.complex.withHeadInterpretation E).cos (env "e" + env "f" * v)) ^ 2) * hκ⟩

theorem rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.heads rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts.heads]) rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule076PowerOfQuadraticBinomialInLinearInSinAndCosRewritingAwayFromBranchCuts]))

end OSR.Rubi

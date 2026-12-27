module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.Statements
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.LocallyConstantRatios

@[expose] public section

/-!
# Rubi section 4.1.7: rules that need fewer conditions off the branch cut

For `b = -a` the new base `1 + b sin(e + f x)^2 / a` is `cos(e + f x)^2`. Its zeros are on the branch
cut, which the statement leaves out, so over ℂ the rule needs no condition on `a + b`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.IntegrationFindings OSR.Rubi.Stated.Common

/-- RUBI 4.1.7 #9 without the condition `a + b ≠ 0`. -/
def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts : CalculusRule where
  id := "integration.rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2))
  result := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.var "a") (.int (-1))))) (.int 2)))]
  independent := ["a", "b", "e", "f"]
  conditions := [.defined (.app1 .ln (.var "a")),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "f") (.int 0)]
  offCutComplex := [(.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2))) (.pow (.var "a") (.int (-1)))))]
  priority := 17815
  description := "RUBI 4.1.7 #9, off the branch cut"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p:9" "4 Trig functions/4.1 Sine/4.1.7 (d trig)^m (a+b (c sin)^n)^p.m#9"

noncomputable def rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.body F'
      [((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "b")
        (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))
        (.pow (.var "a") (.int (-1))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions F' rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.result rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f at *
  obtain ⟨q1, q2, q3, q4⟩ := hc
  have hz0 := hz
  have k0 : (a : 𝕜) ≠ 0 := by simp_all
  have e0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) = (a) *
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) := by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done)
  have v0 := L.pow.ne_zero _ _ hz0
  have u0 : (a + (b * (I.sin ((e + (f * x)))) ^ 2)) ≠ 0 := fun h => mul_ne_zero k0 v0
      (e0.symm.trans h)
  have ru : I.rootDefined ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    first | exact hF | exact hF.1 | exact hF.2 | exact hF.1.1 | exact hF.1.2 | exact hF.2.1 | exact
      hF.2.2 |
      exact hF.1.1.1 | exact hF.1.1.2 | exact hF.1.2.1 | exact hF.2.1.1 | exact hF.2.1.2 | grind
  have rv := L.root_of_half _ _ 1 hz0 (by norm_num)
  have ru0 := L.root_ne_zero ru u0
  have rv0 := L.root_ne_zero rv v0
  have h5 : I.root ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 *
      (I.root ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2)⁻¹ * I.root
      ((1 + ((b * (I.sin ((e + (f * x)))) ^ 2) * (a)⁻¹))) 2 = I.root
      ((a + (b * (I.sin ((e + (f * x)))) ^ 2))) 2 := by
    rw [mul_assoc, inv_mul_cancel₀ rv0, mul_one]
  have l := logarithmic_derivative_eq_of_proportional (u' := (b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1))))) (v' := ((b * (2 * I.sin ((e + (f * x))) ^ 1 *
      (I.cos (e + (f * x)) * (f * 1)))) * (a)⁻¹)) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination 2⁻¹ * l
  · linear_combination 1 * h5

theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.conditions rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.body rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hc'
  simp only [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hv ⊢
      try grind,
      (((hasNonzeroDerivativeNear_sin_sq ((env "e")) (b := (env "f")) (by simp_all) t).const_mul
        (c := (env "b") * ((env "a"))⁻¹) (by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts] at hc
      grind)).const_add (1)).congr fun v => by
      slope_values [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts] <;>
      first | rfl | ring1 | (field_simp; ring1) | (field_simp; done) |
        (simp only [show ∀ z, (FieldInterpretation.complex.withHeadInterpretation E).sin z = Complex.sin z from fun _ => rfl];
          ring1)⟩

/-- Off the branch cut of the new base, over ℂ, also for `b = -a`. -/
theorem rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.heads rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts.heads]) rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts_branch_cuts_thin_complex (.inl rfl)
    fun E => rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_01_07Rule010SqrtOfQuadraticBinomialInSinRewritingAwayFromBranchCuts]))

end OSR.Rubi

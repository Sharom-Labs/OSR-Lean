module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules021To022
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter06.Section06_07_07.ProofsRule021ExpTimesSechPowerClosedForm
import OSR.Rubi.Stated.Common
import OSR.Toolkit.AddedTerm
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Reflect the phase to evaluate the hypergeometric result on its opposite chart. -/
def rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit : CalculusRule := { rubi06_07_07Rule021ExpTimesSechPowerClosedForm with
  id := "integration.rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.int 2) (.var "n")) (.app1 .exp (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x")))))) (.pow (.var "F") (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "n")) (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F")))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.var "n"), (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "e"))) (.int (-1))))), (.app2 .add (.app2 .add (.int 1) (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "e"))) (.int (-1))))), (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x"))))))])))
  conditions := [.int (.var "n"),
    .ne (.app2 .mul (.int (-1)) (.var "e")) (.int 0),
    .or (.nint (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "e"))) (.int (-1)))))) (.gt (.app2 .add (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app1 .ln (.var "F"))) (.pow (.app2 .mul (.int 2) (.app2 .mul (.int (-1)) (.var "e"))) (.int (-1))))) (.int 0))]
  offCutComplex := [(.app2 .add (.int 1) (.app1 .exp (.app2 .mul (.int 2) (.app2 .add (.app2 .mul (.int (-1)) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "x"))))))] }

noncomputable def rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.heads : List HeadSemantics := rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads

private theorem reflected_sech_slit_thin (E : HeadInterpretation ℂ) : BranchCutsAreThin
    (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.conditions rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.body rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.offCutComplex := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have hSlope := hc _ (List.mem_of_getElem? (i := 1) rfl)
  have hef : env "e" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hSlope
  refine ⟨.of_forall fun v => by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, DefinedWithPowers, evalWithPowers], ?_⟩
  have h : HasNonzeroDerivativeNear t _ := hasNonzeroDerivativeNear_of_hasDerivAt (t := t) (fun v =>
    ((((hasDerivAt_id v).const_mul (-env "e")).const_add (-env "d")).const_mul 2).cexp.const_add 1)
    (.of_forall fun v => by simp [hef, Complex.exp_ne_zero])
  simpa [evalWithPowers, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, id] using h

/-- The reflected formula uses the same derivative proof after negating the phase parameters. -/
theorem rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit_holds_complex :
    rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.HoldsForAllExponentsWithHeads rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.heads .complex :=
  holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["c"] (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl
    (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule021ExpTimesSechPowerClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.heads, rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads, Heads.hypergeometric2F1])
    (fun E _ => reflected_sech_slit_thin E) fun E hE env hc t hF hS => by
      let env' := Function.update (Function.update env "d" (-env "d")) "e" (-env "e")
      have hphase (v : ℂ) : -env "d" + -(env "e" * v) = -(env "d" + env "e" * v) := by ring
      have hcosh (v : ℂ) : Complex.cosh (-env "d" + -(env "e" * v)) = Complex.cosh (env "d" + env "e" * v) := by
        rw [hphase, Complex.cosh_neg]
      have hsech (v : ℂ) : ComplexFunctions.sech (-env "d" + -(env "e" * v)) = ComplexFunctions.sech (env "d" + env "e" * v) := by
        simp only [ComplexFunctions.sech, hcosh]
      have hdom : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env' "x" v) rubi06_07_07Rule021ExpTimesSechPowerClosedForm.body := by
        filter_upwards [hF] with v hv
        simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, DefinedWithPowers, evalWithPowers, env', Function.update,
          FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, neg_mul, hcosh, hsech] using hv
      have hcond : ∀ c ∈ rubi06_07_07Rule021ExpTimesSechPowerClosedForm.conditions,
          ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env' c := by
        intro c hm
        simp only [rubi06_07_07Rule021ExpTimesSechPowerClosedForm, List.mem_cons, List.mem_nil_iff, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact hc _ (List.mem_of_getElem? (i := 0) rfl)
        · simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env', Function.update] using hc _ (List.mem_of_getElem? (i := 1) rfl)
        · simpa only [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, env', Function.update_self,
            Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
            Int.cast_zero, neg_one_mul, true_and, and_true] using hc _ (List.mem_of_getElem? (i := 2) rfl)
      have h := rubi06_07_07Rule021ExpTimesSechPowerClosedForm_result_hasDerivAt_integrand (PowerDerivativeLaws.complexWithHeads E)
        (PowerAlgebraLaws.complex_with_heads E)
        (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit.heads, rubi06_07_07Rule021ExpTimesSechPowerClosedForm.heads]) hE)
        (TrigAndExpLaws.complexWithHeads E)
        (fun B hB => not_isNonpositiveInteger_iff.2 fun k hk => by
          have h1 : 0 < B.re := hB.2.2
          have h2 : (0 : ℝ) ≤ k := k.cast_nonneg
          have h3 := congrArg Complex.re hk
          simp at h3
          linarith)
        (fun k u => Complex.exp_int_mul u k) env' hcond t hdom
        (hS.mono fun v hv => by
          have hz := hv _ (List.mem_singleton.2 rfl)
          simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, env', Function.update, sub_neg_eq_add] using hz)
      constructor
      · simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
          evalArgumentsWithPowers, env', Function.update] using h.1
      · simpa [rubi06_07_07Rule021ExpTimesSechPowerClosedFormOnReflectedHypergeometricSlit, rubi06_07_07Rule021ExpTimesSechPowerClosedForm, evalWithPowers, evalArgumentsWithPowers,
          env', Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
          neg_mul, hsech] using h.2

end OSR.Rubi

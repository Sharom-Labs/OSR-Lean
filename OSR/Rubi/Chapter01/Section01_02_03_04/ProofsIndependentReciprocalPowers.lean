module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.ReciprocalPowerNormalization
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Power normalization with independent exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents`, with the condition in the older form: the power has a value off the cut only. -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers : CalculusRule :=
  { rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting with
    id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers"
    conditions := [.ne (.var "e") (.int 0),
      .or (.ne (.var "mn") (.int 0)) (.defined (.pow (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1))))) (.pow (.int 2) (.int (-1)))))]
    result := .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q"))
      (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.var "mn") (.var "q"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))) (.var "q"))) (.int (-1)))) (.var "I1")
    description := "Power normalization with independent exponents" }

def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.conditions rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.body F'
      [((.var "x"), (.var "m")), ((.var "x"), (.var "mn")),
        ((.var "x"), (.app2 .mul (.var "mn") (.var "q"))),
        ((.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d")
        (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))),
        (.var "q"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.conditions F' rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.result rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc hF ⊢
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "mn" = mn,
    env "n2" = n2, env "p" = p, env "q" = q at *
  generalize env "m" = m at *
  obtain ⟨hm, hmn, hxq, hv⟩ := hz
  have hu := hF.1.2.2
  have hm' := (PowerEquals.self hm).add L (PowerEquals.self hxq)
  have hmx := hm'.1
  have he := hc.1
  have hu0 := L.pow.ne_zero _ _ hu
  have hv0 := L.pow.ne_zero _ _ hv
  have hx0 := L.pow.ne_zero _ _ hmn
  have ⟨hxneg, hxd, hxnd, hl⟩ := logarithmic_derivative_binomial_normalization L hmn he hu0 hv0
  have hxqn := L.alg.ne_zero _ _ hxq
  have hvn := L.alg.ne_zero _ _ hv
  refine ⟨by grind, by grind, ?_, ?_⟩
  · linear_combination q * hl
  · rw [hm'.2]
    generalize P.pow x (mn * q) = xq at *
    generalize P.pow (1 + d * P.pow x (-1 * mn) * e⁻¹) q = vq at *
    field_simp


private theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_cuts (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.conditions rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.body rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env hc t hF e he => ?_
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting, List.mem_cons, List.not_mem_nil, or_false] at he
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers] at hc
  slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hc
  have hp : ∀ᶠ w in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined w (env "mn") :=
    hF.mono fun w hw => by
      simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hw
      slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting] at hw
      exact hw.1.2.1
  have hcond : env "mn" ≠ 0 ∨ 1 + env "d" * (env "e")⁻¹ ∈ Complex.slitPlane := by
    rcases hc.2 with h | h
    · exact .inl h
    · change DefinedWithPowers _ _ _ _ at h
      read_rule at h
      simp only [PowerExtension.complexWithHeads, Complex.cpow_neg_one] at h
      have hn : ∀ j : ℤ, (1 / 2 : ℂ) ≠ j := by
        simpa [div_eq_mul_inv] using (not_integer 1 2 (by decide) (by norm_num))
      norm_num at h
      rcases h.2 with ⟨j, hj, _⟩ | (hh | ⟨_, j, hj⟩)
      · exact (hn j (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hj)).elim
      · exact .inr hh
      · exact (hn j hj).elim
  rcases he with rfl | rfl
  · exact ⟨.of_forall fun w => by slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting],
      .inl ((HasNonzeroDerivativeNear.var t).congr fun w => by slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting])⟩
  · refine ⟨hp.mono fun w hw => ?_, ?_⟩
    · slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
      exact ⟨(((PowerEquals.self hw).zpow (InterpretationLaws.complexWithHeads E) (-1)).congr
        (b := -1 * env "mn") (by push_cast; ring)).1, hc.1⟩
    · have heq (w : ℂ) : exprValue (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env "x" w) (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "mn")))) (.pow (.var "e") (.int (-1))))) =
          1 + env "d" * (PowerExtension.complexWithHeads E).pow w (-1 * env "mn") * (env "e")⁻¹ := by
        slope_values [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]
      simp only [heq]
      exact binomial_normalization_varies_or_off_cut hp hcond


theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.heads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers .complex :=
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.heads]) rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_cuts (.inl rfl)
    fun E => rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting]))

private def independentExponentsSample105 : String → ℂ
  | "d" | "mn" => 0
  | _ => 1

/-- The former exponent equation fails at a point where the new bases and the input have values. -/
private theorem independent_exponents_105_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentExponentsSample105
    let r := rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting.conditions[1]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers, rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewriting, List.getElem!_cons_succ, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentExponentsSample105, PowerExtension.complexWithHeads, Complex.slitPlane,
    Complex.cpow_zero, Complex.cpow_neg_one]

/-- Normalize the selected power without constraining the exponents of the untouched factor. -/
def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents : CalculusRule :=
  { rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers with
    id := "integration.rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents"
    conditions := [.ne (.var "e") (.int 0),
      .or (.ne (.var "mn") (.int 0)) (.offCutComplex (.app2 .add (.int 1) (.app2 .mul (.var "d") (.pow (.var "e") (.int (-1))))))] }

noncomputable def rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents_holds_complex :
    rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.conditions) (by decide) (by simp [rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers.heads])
    rubi01_02_03_04Rule105XPowerTimesTwoBinomialPowersRewritingIndependentExponents.withDefinedPowers_holds_complex

end OSR.Rubi

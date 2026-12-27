module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Power normalization with independent exponents -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalize the selected power without constraining the exponents of the untouched factor. -/
def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents : CalculusRule :=
  { rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents"
    conditions := []
    result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
      (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))))]
    description := "Power normalization with independent exponents" }

def rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.heads : List HeadSemantics := []

private theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) {F' :
    Expr}
    (hB : RestrictedIntegrandHasValueAndPowers I P rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.body F'
      [((.var "x"), (.var "m"))]) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.conditions F' rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.result rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.integrals := by
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hz
  simp only [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF ⊢
  slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting] at hc hF hz ⊢
  generalize env "f" = f, env "m" = m at *
  have hz0 := L.pow.ne_zero _ _ hz
  have hfx := L.pow.ne_zero _ _ hF.1.1
  have hf := left_ne_zero_of_mul hfx
  have hx := PowerEquals.self hz
  have hp := ((PowerEquals.int L hz0 (-1)).add L hx).congr (b := m + -1) (by push_cast; ring)
  have hu := PowerEquals.self hF.1.1
  have hshift := ((PowerEquals.int L hfx (-1)).add L hu).congr (b := m + -1) (by push_cast; ring)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · field_simp
    simp
  · have hn := hx.ne_zero L
    generalize P.pow x m = xm at *
    field_simp


private theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents_cuts (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.conditions rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.body rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.offCutComplex := by
  refine branchCutsAreThin_of_varying_or_slitPlane_bases fun env _ t _ e he => ?_
  simp only [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.mem_singleton] at he
  subst e
  exact ⟨.of_forall fun w => by slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting],
    .inl ((HasNonzeroDerivativeNear.var t).congr fun w => by slope_values [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting])⟩


theorem rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.heads rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents.heads]) rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents_cuts (.inl rfl)
    fun E => rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents_holds_of_laws (InterpretationLaws.complexWithHeads E) (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting]))

private def independentExponentsSample110 : String → ℂ
  | "f" | "m" => 2
  | _ => 1

/-- The former exponent equation fails at a point where the new bases and the input have values. -/
private theorem independent_exponents_110_applies_complex :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env := independentExponentsSample110
    let r := rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions[1]! ∧
      ¬ ConditionHoldsWithPowers I P env rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions[2]! := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewritingIndependentExponents, rubi01_02_03_04Rule110XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, List.getElem!_cons_succ, List.getElem!_cons_zero,
    List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  read_rule
  norm_num [independentExponentsSample110, PowerExtension.complexWithHeads, Complex.slitPlane,
    Complex.cpow_zero, Complex.cpow_neg_one]

end OSR.Rubi

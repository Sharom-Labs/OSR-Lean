module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.WeightedIntegral

@[expose] public noncomputable section

/-! # Normalizing a monomial weight without differentiating its logarithmic factor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Normalize the monomial away from the cut of `x`, with no restriction on the
order or argument of the logarithm. The logarithmic power stays in the integral. -/
def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut : CalculusRule :=
  { rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut"
    conditions := []
    offCutComplex := [.var "x"]
    description := "Normalize the monomial weight off the cut of x without differentiating the logarithm" }

def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut.heads : List HeadSemantics := []

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut.heads
      rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut.heads], fun E _ => ⟨?_, ?_⟩⟩
  · exact branchCutsAreThin_of_moves (by decide)
  have L := InterpretationLaws.complexWithHeads E
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env _ x hF => ?_
  simp only [CalculusRule.awayFromBranchCuts] at hF ⊢
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex] at hF
  obtain ⟨hF, hx⟩ := hF
  have hx := (hx _ (List.mem_cons_self ..)).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut,
    rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting,
    L.evalWithPowers_eq_exprValue_and_defined_iff] at hF hx ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF hx ⊢
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : (PowerExtension.complexWithHeads E).powDefined x (env "m" * env "q") := .inl hx
  have h7 := L.alg.ne_zero _ _ h6
  exact ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, hasDerivAt_zero_nested_pow_ratio L h1 h2 h6⟩

def monomialNormalizationSample (s : String) : ℂ :=
  if s = "n" then 0 else if s = "c" then -1 else 1

/-- A constant logarithm on the negative real axis has a defined source and residual. -/
theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut_instance :
    let r := rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut
    let I := FieldInterpretation.complex.withHeadInterpretation .none
    let P := PowerExtension.complexWithHeads .none
    let env := Function.update monomialNormalizationSample "x" 1
    DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) ∧
      ∀ i ∈ r.integrals, DefinedWithPowers I P env i.2 := by
  have L := InterpretationLaws.complexWithHeads .none
  have h : 1 + Complex.log (-1) ∈ Complex.slitPlane :=
    Or.inl (by simp [Complex.log_neg_one, Complex.mul_re])
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithoutLogCut,
    rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting]
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  simp only [List.mem_singleton, forall_eq]
  simp only [L.evalWithPowers_eq_exprValue_and_defined_iff]
  simp [TermIsDefined, exprValue, Expr.closed,
    monomialNormalizationSample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.one_mem_slitPlane, h]

end OSR.Rubi

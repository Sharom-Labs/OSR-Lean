module

public import OSR.Rubi.Chapter01.Section01_01_03_08.ProofsReciprocalPolynomialPatterns
public import OSR.Toolkit.VariantCoverage
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.MonomialHeadWitness
import OSR.Toolkit.ReciprocalSubstitution

/-! # Reciprocal substitution without distributing nonintegral powers

The printed residual combines an inverse power of the coordinate with
powers of the polynomial and the scaled coordinate. The uncombined
residual retains the scaled coordinate *inside* its original power,
including when the reciprocal coordinate itself is on the cut. -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Apply the same inversion `y=1/x`, retaining the original power bases
at `1/y` and putting only the Jacobian power of `y` outside them. -/
def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal : CalculusRule :=
  let y := Expr.var "x"
  let inv := Expr.pow y (.int (-1))
  { rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut with
    id := rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.id ++ "UncombinedReciprocal"
    conditions := []
    offCutComplex := []
    result := .app2 .mul (.int (-1)) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.app2 .mul
      (.pow (.app2 .mul (.var "c") inv) (.var "m"))
      (.fn "Pq" (.args [inv])))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow inv (.var "n")))) (.var "p")))
      (.pow y (.int (-2))))] }

def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.heads : List HeadSemantics := []

private theorem uncombined_reciprocal_holds {𝕜 : Type} [RCLike 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P "x"
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.conditions
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.body
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.result
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.integrals
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.substs := by
  refine substitutionHoldsForAllExponents_reciprocal L.pow (.inr rfl)
    fun env _ v hF => ?_
  have hv := L.pow.ne_zero_of_variable_pow_occurs "n" (by decide) hF
  refine ⟨hv, ?_⟩
  intro h
  simp only [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution] at h ⊢
  simp only [DefinedWithPowers, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    Function.update_self, Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "n" ≠ "x"),
    Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "b" ≠ "x"),
    Function.update_of_ne (by decide : "p" ≠ "x")] at h ⊢
  have hint (z : 𝕜) (i : ℤ) (hz : z ≠ 0) : P.powDefined z (i : 𝕜) := L.pow.int_defined z i hz
  have he (z : 𝕜) : P.pow z (-2) = (z ^ 2)⁻¹ := by
    simpa using L.pow.pow_int z (-2)
  have hi := L.pow.defined_neg_one (inv_ne_zero hv)
  have hz : P.powDefined v⁻¹ (-2) := by simpa using hint v⁻¹ (-2) (inv_ne_zero hv)
  simp [L.pow.pow_neg_one, inv_inv, hv, he, hi, hz] at h ⊢
  tauto

/-- The reciprocal Jacobian works without splitting any of the source powers. -/
theorem rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal_holds_complex :
    rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.HoldsForAllExponentsWithHeads
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.heads .complex := by
  refine .of_off_all_cuts (by decide) ⟨by simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal.heads,
    AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact uncombined_reciprocal_holds (InterpretationLaws.complexWithHeads E)


/-- The written polynomial and order selectors,
without a branch cut on the reciprocal coordinate. -/
def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten : CalculusRule :=
  { rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut with
    id := rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.id ++ "AsWritten"
    conditions := rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut.conditions.take 4
    offCutComplex := [] }

noncomputable def rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.heads : List HeadSemantics :=
  rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads

private def reciprocalCutSample (s : String) : ℂ :=
  if s = "c" || s = "n" then -1 else if s = "a" then 2 else if s = "m" then Complex.I else 1

private theorem polynomialOfFunction_one :
    Heads.polynomialOfFunction (fun _ : ℂ => 1) = 1 :=
  Heads.polynomialOfFunction_eq fun _ => by simp

private theorem isPolynomialFunction_one :
    Heads.IsPolynomialFunction (⟨fun _ : ℂ => 1, fun _ => True⟩ : PartialFunction ℂ) :=
  ⟨1, fun _ => by simp⟩

private theorem cut_imaginary_order_not_int (k : ℤ) : (Complex.I + 2) ≠ k := by
  intro h
  have h' := congrArg Complex.im h
  norm_num at h'

private theorem reciprocal_polynomial_witness_admits :
    (monomialHeads (K := ℂ) 0).Admits HeadSemantics.complex rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.heads := by
  intro k hk meaning hm
  simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.heads, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution.heads] at hk
  rcases hk with rfl | rfl <;>
    simp [Heads.isPolynomial, Heads.polynomialDegree, Heads.polynomialCoefficient] at hm <;>
    subst meaning <;>
    simp [HeadInterpretation.GivesMeaning, monomialHeads, Heads.isPolynomial, Heads.polynomialDegree,
      Heads.polynomialCoefficient, HeadInterpretation.ofList, lookupMeaning, List.find?_cons,
      Heads.polynomialCoefficientMeaning, Heads.polynomialDegreeMeaning, Heads.isPolynomialMeaning]

private theorem reciprocal_sample_conditions :
    ∀ c ∈ rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation (monomialHeads 0))
        (PowerExtension.complexWithHeads (monomialHeads 0)) reciprocalCutSample c := by
  intro c hc
  simp only [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    monomial_heads [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
      polynomialOfFunction_one, isPolynomialFunction_one, reciprocalCutSample,
      FieldInterpretation.complex, PowerExtension.complexWithHeads]
  intro q hq
  have hq' := congrArg Complex.im hq
  norm_num at hq'

private theorem reciprocal_sample_source :
    ∀ᶠ z : ℂ in 𝓝 (-1), DefinedWithPowers
      (FieldInterpretation.complex.withHeadInterpretation (monomialHeads 0))
      (PowerExtension.complexWithHeads (monomialHeads 0)) (Function.update reciprocalCutSample "x" z)
      rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.body := by
  have h1 : ∀ᶠ z : ℂ in 𝓝 (-1), -z ∈ Complex.slitPlane :=
    (continuous_neg.continuousAt (x := (-1 : ℂ))).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  have h2 : ∀ᶠ z : ℂ in 𝓝 (-1), 2 + z⁻¹ ∈ Complex.slitPlane :=
    (continuousAt_const.add (continuousAt_inv₀ (show (-1 : ℂ) ≠ 0 by norm_num))).eventually_mem
      (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  filter_upwards [h1, h2] with z hz hb
  have h0 : z ≠ 0 := by exact neg_ne_zero.mp (Complex.slitPlane_ne_zero hz)
  monomial_heads [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution, DefinedWithPowers, reciprocalCutSample,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_neg_one,
    DefinedArgumentsWithPowers, hz, hb, h0]
  exact Or.inr ⟨-1, by norm_num⟩

/-- With `Pq=1`, `n=-1`, `m=i`, `a=2`, `c=-1`, and `b=p=1`, the source is
regular at `x=-1`. The literal residual requires `(-1)^(i+2)`. -/
theorem rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten_not_holds_complex :
    ¬ rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.HoldsForAllExponentsWithHeads rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.heads .complex := by
  intro h
  refine new_integrand_defined_at (x := "x") h ⟨rfl, rfl, rfl⟩ rfl rfl
    reciprocal_polynomial_witness_admits rfl reciprocalCutSample ?_ (-1) ?_ ?_ ?_
  · constants_off_cuts [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution, reciprocalCutSample,
      monomialHeads, Complex.mem_slitPlane_iff]
  · exact reciprocal_sample_conditions
  · exact reciprocal_sample_source
  · monomial_heads [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCut, rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitution, DefinedWithPowers, reciprocalCutSample,
      FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.cpow_neg_one,
      Complex.mem_slitPlane_iff, cut_imaginary_order_not_int, DefinedArgumentsWithPowers,
      polynomialOfFunction_one, isPolynomialFunction_one]

/-- The unchanged reciprocal integrand is covered even when the printed residual is on a cut. -/
theorem rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten_covered_by_variants_complex :
    rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.CoveredByVariants rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.heads
      [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal] .complex := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro v hv
    simp only [List.mem_singleton] at hv
    subst v
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨monomialHeads 0, reciprocalCutSample, -1, reciprocal_polynomial_witness_admits, ?_, ?_⟩
    · intro c hc
      exact conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers
        (PrincipalValueLaws.complexWithHeads _) (by
          have ht : rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.conditions.all Condition.hasNoConstantBases = true := by decide
          exact List.all_eq_true.mp ht c hc) (reciprocal_sample_conditions c hc)
    · exact reciprocal_sample_source.mono fun z hz =>
        hasValueOffCuts_of_definedWithPowers (PrincipalValueLaws.complexWithHeads _)
          rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutAsWritten.varyingVariables hz
  · intro E _ env t h
    refine ⟨rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal, by simp,
      by simp [rubi01_01_03_08Rule023XPowerTimesPolynomialTimesBinomialPowerSubstitutionAsPrintedOffReciprocalCutUncombinedReciprocal], ?_⟩
    exact h.2

end OSR.Rubi

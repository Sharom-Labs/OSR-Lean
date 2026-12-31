module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Raising the two quadratic powers without dividing by their intercepts -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace QuadraticPairOrderRaising

abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev firstBase := BinomialOrderSplitting.binomial "a" "b" (.pow (v "x") (.int 2))
abbrev secondBase := BinomialOrderSplitting.binomial "c" "d" (.pow (v "x") (.int 2))
abbrev delta := add (mul (v "b") (v "c")) (mul (mul (.int (-1)) (v "a")) (v "d"))
abbrev up (p : String) := add (v p) (.int 1)

end QuadraticPairOrderRaising

open QuadraticPairOrderRaising

/-- Multiply the source by `(b*secondBase-d*firstBase)/(b*c-a*d)`. This raises one order in
 each residual and uses the determinant already tested by the release. -/
def rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders : CalculusRule :=
  { rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.id ++ "ByRaisingBothOrders"
    shape := .antiderivRec
    result := add (mul (mul (mul (.int (-1)) (v "d")) (.pow delta (.int (-1)))) (v "I1"))
      (mul (mul (v "b") (.pow delta (.int (-1)))) (v "I2"))
    integrals := [("I1", mul (.pow firstBase (up "p")) (.pow secondBase (v "q"))),
      ("I2", mul (.pow firstBase (v "p")) (.pow secondBase (up "q")))] }

set_option linter.unusedSimpArgs false in
private theorem raising_reduction {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.conditions rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.body
      rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.result rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, firstBase, secondBase,
    BinomialOrderSplitting.binomial, delta, up, v, add, mul] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true, ite_false]
  read_rule
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  have h1 := L.pow.defined_add_one hF.1
  have h2 := L.pow.defined_add_one hF.2
  have hn := hc.1
  refine ⟨⟨⟨h1, hF.2⟩, ⟨hF.1, h2⟩⟩, ⟨hn, hn⟩, ?_⟩
  rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hF.1), L.pow.pow_add_one q (L.pow.ne_zero _ _ hF.2)]
  generalize P.pow (a + b * x ^ 2) p = u, P.pow (c + d * x ^ 2) q = w
  calc
    _ = (b * c + -1 * a * d) * (b * c + -1 * a * d)⁻¹ * (u * w) := by ring
    _ = u * w := by rw [mul_inv_cancel₀ hn, one_mul]

def rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.heads rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.heads], fun E _ => raising_reduction (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.heads rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders.heads], fun E _ => raising_reduction (InterpretationLaws.complexWithHeads E)⟩

private def sample {𝕜 : Type} [Field 𝕜] (s : String) : 𝕜 :=
  if s = "a" ∨ s = "d" then 0 else if s = "p" then -3/2 else if s = "q" then -1 else 1

def rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.heads [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.heads], ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, sample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · simp only [CoverageReading.real]
    have hx : ∀ᶠ x : ℝ in 𝓝 1, 0 < x ^ 2 :=
      (show ContinuousAt (fun x : ℝ => x ^ 2) 1 by fun_prop).eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hx] with x hx
    real_defined [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, sample, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
      PowerExtension.realWithHeads, Function.update, hx, intValue?_eq_some_iff]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

theorem rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.heads [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedFormByRaisingBothOrders] .complex := by
  let E : HeadInterpretation ℂ := .none
  refine ⟨by simp, ?_, ⟨E, sample, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm.heads], ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.complex]
    complex_defined [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, sample, FieldInterpretation.withHeadInterpretation]
  · simp only [CoverageReading.complex]
    have hx : ∀ᶠ x : ℂ in 𝓝 1, x ^ 2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun x : ℂ => x ^ 2) 1 by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [hx] with x hx
    complex_defined [rubi01_01_02_03Rule016TwoQuadraticBinomialPowersClosedForm, sample, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hx, Complex.mem_slitPlane_iff]
    exact Or.inl (Complex.mem_slitPlane_iff.1 hx)
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi

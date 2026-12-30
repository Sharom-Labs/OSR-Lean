module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedConstantFactor
public import OSR.Toolkit.RealMonomialMagnitude
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section


/-! # Scaled monomial powers with an intact radical weight -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample OSR.Toolkit.RealMonomialMagnitude

/-- Keep the written mathematical selectors without the proof-only exclusion. -/
def rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting with
    id := rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:90"
    conditions := [.ne realMonomialDiscriminant (z 0), .eq (squareExpr (v "m")) (mul (z 1) (inv (z 4)))]
    excluded := []
    offCutComplex := [] }

/-- Extract the magnitude of the scale without changing the original integrand. -/
def rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting with
    id := rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting.id ++ "ByRealMagnitude"
    conditions := tests "m"
    result := result "e" "m"
    integrals := [("I1", mul (normalized "m") radicalWeight)]
    excluded := []
    offCutComplex := [] }

theorem rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude_holds_real : rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (holds radicalWeight "e" "m" (by decide) (by decide) (by decide) (by decide) (by decide))

private def radicalWitness (s : String) : ℝ :=
  if s = "e" then -1 else if s = "m" then 1/2 else if s = "b" then 0 else 1

/-- The order in the square-root selector, of either sign, is nonintegral. -/
private theorem nonintegral_of_square_order {u : ℝ} (h : u^2 = 4⁻¹) (k : ℤ) : u ≠ k := by
  rintro rfl
  have h₁ : ((4*k^2 : ℤ) : ℝ) = 1 := by push_cast; nlinarith
  have h₂ : (4*k^2 : ℤ) = 1 := by exact_mod_cast h₁
  omega

private theorem half_ne_int (k : ℤ) : (1/2 : ℝ) ≠ k :=
  nonintegral_of_square_order (by norm_num) k

private theorem positive_radicand : ∀ᶠ t : ℝ in 𝓝 (-1), 0 < -t ∧ 0 < 1+t^2 := by
  filter_upwards [gt_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
  exact ⟨neg_pos.mpr ht, by positivity⟩

local macro "read_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    intValue?_eq_some_iff, List.head!, realMonomialFirstResultant, realMonomialDiscriminant,
    v, z, squareExpr, inv, add, mul, half_ne_int])

/-- The printed coefficient is undefined at an interior point of the written source. -/
theorem rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted) rfl ?_ radicalWitness (-1) ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    rfl
  · read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, radicalWitness]
  · filter_upwards [positive_radicand] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, radicalWitness, ht, hq, ht.ne', hq.ne']
  · intro Φ
    read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, radicalWitness, assignmentWithIntegralValues]

/-- The magnitude split imposes no further guard on the written source. -/
theorem rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted [] [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude] .real := by
  refine ⟨by simp, ?_, ⟨.none, radicalWitness, -1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, radicalWitness]
  · filter_upwards [positive_radicand] with t ⟨ht, hq⟩
    read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted, rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewriting, radicalWitness, ht, hq, ht.ne', hq.ne']
  · intro E _ env t ht
    refine ⟨rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude, by simp, ?_, ht.2⟩
    intro cond hc
    simp only [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude, tests, List.mem_cons, List.not_mem_nil, or_false] at hc
    subst cond
    have h := ht.1 (.eq (squareExpr (v "m")) (mul (z 1) (inv (z 4)))) (by simp [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingAsPrinted])
    have hsq : env "m"^2 = 4⁻¹ := by
      have hv := h.2.2
      norm_num [squareExpr, v, z, mul, inv, evalWithPowers] at hv
      simpa [PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_neg_one] using hv
    read_witness [rubi01_02_01_02Version4_16Rule090XPowerOverSqrtQuadraticRewritingByRealMagnitude, tests, FieldInterpretation.real, nonintegral_of_square_order hsq]


end OSR.Rubi

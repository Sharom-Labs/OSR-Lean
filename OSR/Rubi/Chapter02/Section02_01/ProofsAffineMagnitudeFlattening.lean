module

public import OSR.Rubi.Chapter02.Section02_01.StatedUnreleasedRule014AndVersion4_16Rule011
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Use the published selectors and the literal flattened power, without an added sign restriction. -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted : CalculusRule :=
  { rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting with
    id := rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
    offCutComplex := [] }

def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.heads : List HeadSemantics := []

private def flattenedWitness (s : String) : ℝ :=
  if s = "d" then -1 else if s = "m" then 1 / 4 else
  if s = "F" ∨ s = "k" ∨ s = "v0" ∨ s = "v1" then 2 else 1

private theorem small_order_not_integer {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : ∀ j : ℤ, y ≠ j := by
  intro j h
  have p : (0 : ℤ) < j := by exact_mod_cast (show (0 : ℝ) < j by linarith)
  have q : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < 1 by linarith)
  omega

private theorem flattening_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted flattenedWitness 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
    have nq := small_order_not_integer (y := 1 / 4) (by norm_num) (by norm_num)
    rcases hc with rfl | rfl | rfl <;>
      real_defined [CoverageReading.real, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, flattenedWitness, intValue?_eq_some_iff, nq]
  · filter_upwards [gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with v hv
    have hA : (-1 + v : ℝ) ≠ 0 := by linarith
    have hs : 0 < (-1 + v : ℝ) ^ (2 : ℕ) := sq_pos_of_ne_zero hA
    have ht : 0 < (2 : ℝ) ^ (2 + 2*v : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have ht' : 0 < 1 + (2 : ℝ) ^ (2 + 2*v : ℝ) := by positivity
    real_defined [CoverageReading.real, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, flattenedWitness, hA, hs, ht, ht', Real.rpow_one, Real.rpow_two]
    exact Or.inr ⟨2, by norm_num⟩

/-- At `x=0`, take `u=(x-1)^2`, `v=2 (1+x)` before expansion, `F=2`, `m=1/4`,
and the remaining parameters one. The factored `v` is linear without matching the
expanded affine form. The inner square is positive, but the residual takes `(-1)^(1/2)`. -/
theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted_not_holds_real :
    ¬ rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  have state := flattening_source E
  have H := h.2 E (by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted) rfl flattenedWitness 0
    state.1 state.2 ("I1", rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.integrals[0]!.2) (by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting]) ?_ H
  have nh := small_order_not_integer (y := 1 / 2) (by norm_num) (by norm_num)
  real_defined [CoverageReading.real, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, flattenedWitness, nh, Real.rpow_two]

abbrev flattenedBase : Expr := .app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))
abbrev nestedAffinePower : Expr := .pow (.pow flattenedBase (.var "k")) (.var "m")
abbrev flattenedMagnitude : Expr := .pow (.app1 .abs flattenedBase) (.app2 .mul (.var "k") (.var "m"))

/-- Flatten on the magnitude and keep any sign in the locally constant quotient. -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening : CalculusRule :=
  { rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted with
    id := rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.id ++ "WithMagnitudeFlattening"
    legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
    conditions := []
    result := .app2 .mul (.app2 .mul nestedAffinePower (.pow flattenedMagnitude (.int (-1)))) (.var "I1")
    integrals := [("I1", .app2 .mul flattenedMagnitude (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p")))] }

def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.heads : List HeadSemantics := []

private theorem magnitude_flattening_holds (E : HeadInterpretation ℝ) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.conditions rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.body rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.result rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.integrals := by
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env _ t hN => ?_
  have h := hN.self_of_nhds
  slope_values [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening] at h ⊢
  simp only [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted,
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting] at h ⊢
  simp (config := {decide := true}) only [flattenedMagnitude, flattenedBase, TermIsDefined, exprValue, Expr.closed, Bool.false_and, false_and,
    false_or, true_and, Function.update_self, Function.update_of_ne, String.reduceEq,
    not_false_eq_true, ne_eq, Bool.false_eq_true, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at h ⊢
  let U := fun v : ℝ => env "d" + env "e" * v
  have hI : P.powDefined (U t) (env "k") := h.1.1
  have hO : P.powDefined (P.pow (U t) (env "k")) (env "m") := h.1.2
  have hu0 := L.pow.ne_zero _ _ hI
  have hD := ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have sU := HasLogarithmicDerivativeAt.of_deriv hD hu0
  have sA := sU.abs E
  have hR := pow_defined_abs (E := E) hu0 (env "k" * env "m")
  have hR0 : P.pow |U t| (env "k" * env "m") ≠ 0 := L.alg.ne_zero _ _ hR
  have ds := L.hasDerivAt_pow_div_pow_eq_zero (sU.pow L hI) sA hO hR (by ring)
  simp (config := {decide := true}) only [AllIntegrandsDefined, TermIsDefined, exprValue, Expr.closed, Bool.false_and,
    false_and, false_or, true_and, Function.update_self, Function.update_of_ne, String.reduceEq,
    not_false_eq_true, ne_eq, Bool.false_eq_true, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]

  refine ⟨⟨⟨hR, h.2⟩, trivial⟩, ⟨h.1, hR, hR0⟩, ds, ?_⟩
  dsimp [P, U] at hR0
  rw [mul_assoc, inv_mul_cancel_left₀ hR0]

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening_holds_real : rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.heads .real :=
  ⟨by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening.heads, AllHeadsHaveMeaning], fun E _ => magnitude_flattening_holds E⟩

/-- The magnitude flattening covers the whole written real source. -/
theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted_covered_by_variants_real : rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.CoveredByVariants rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.heads [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening] .real := by
  refine ⟨by simp, ?_, ⟨HeadInterpretation.none, flattenedWitness, 0, ?_, flattening_source _⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAsPrinted.heads, HeadInterpretation.Admits]
  · intro E _ env t h
    exact ⟨rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening, List.mem_singleton_self _, by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithMagnitudeFlattening], h.2⟩

end OSR.Rubi

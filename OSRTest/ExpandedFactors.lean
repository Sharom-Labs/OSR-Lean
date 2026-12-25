module

public import OSR.Rubi.Chapter01.Section01_01_02_07.ProofsRules026To028WithExplicitExpansions
public import OSR.Toolkit.PolynomialExpansion

@[expose] public section

/-!
# Integrals with the expansion written out: worked and must-fail tests

* `square_expansion`: the sum over binomial coefficients for `p = 2` is `1 + 2 x + x^2`.
* `root_times_square`: RUBI 1.1.2.7 #26 with `n = 1/2` and `p = 2`, in plain Mathlib terms.  So its
  conditions can be met, and the other factor may have an exponent that is not an integer.
* `negative_exponent_sum`: must fail for `p = -1`.  The sum has no terms, and `(1 + x)^(-1)` is not 0.
  So the condition that `p` is not negative is needed.
* `degree_of_zero_not_defined`: must fail for the polynomial 0.  The sum over its coefficients has no
  upper limit.  So the condition that the degree is defined is needed.
-/

namespace OSRTest.ExpandedFactors

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads OSR.Toolkit Filter Topology

variable {E : HeadInterpretation ℝ}

/-- The values `x = t` and `p = q`. -/
noncomputable def values (t q : ℝ) : String → ℝ
  | "x" => t
  | "p" => q
  | _ => 0

theorem square_expansion (hB : E.GivesMeaning binomial.sym binomialMeaning)
    (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning) (t : ℝ) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values t 2)
      (.binomialExpansion (.int 1) (.var "x") (.var "p")) = 1 + 2 * t + t ^ 2 := by
  have h := (binomial_expansion_read (InterpretationLaws.realWithHeads E).pow hB hS (ρ := values t 2) (u := .int 1)
    (w := .var "x") (p := "p") (by decide) (by decide) (by decide) (N := 2) (by simp [values])
    trivial trivial).2
  rw [h]
  simp only [evalWithPowers, values, Int.cast_one]
  ring

/-- Must fail: for `p = -1` the sum is 0, and `(1 + 1)^(-1)` is `1/2`. -/
theorem negative_exponent_sum (hS : E.GivesMeaning finiteSum.sym finiteSumMeaning) :
    evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 1 (-1))
      (.binomialExpansion (.int 1) (.var "x") (.var "p")) ≠ (1 + 1 : ℝ) ^ (-1 : ℤ) := by
  have a : sumRange (((0 : ℤ) : ℝ)) (-1 : ℝ) = ∅ := by
    have h := sumRange_cast (α := ℝ) 0 (-1)
    push_cast at h ⊢
    rw [h]
    rfl
  have h : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (values 1 (-1))
      (.binomialExpansion (.int 1) (.var "x") (.var "p")) = 0 := by
    refine (hS.1 _ _).trans ?_
    change ∑ k ∈ sumRange (((0 : ℤ) : ℝ)) (-1 : ℝ), _ = (0 : ℝ)
    rw [a, Finset.sum_empty]
  rw [h]
  norm_num

/-- Must fail: the polynomial 0 has no degree. -/
theorem degree_of_zero_not_defined (hX : E.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (ρ : String → ℝ) :
    ¬ DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ (Expr.polynomialDegree (.int 0)) := by
  intro h
  exact ((hX.2 _ _).1 h.2.2).2 (polynomialOfFunction_eq fun v => by simp [eval])

/-- The parameters `a = b = c = d = 1`, `n = 1/2`, and `p = 2`. -/
noncomputable def parameters : String → ℝ
  | "a" | "b" | "c" | "d" => 1
  | "n" => 1 / 2
  | "p" => 2
  | _ => 0

open OSR.Rubi in
/-- `∫ √(1 + x) (1 + x^2)^2 dx = ∫ √(1 + x) (1 + 2 x^2 + x^4) dx` at every `t > -1`. -/
theorem root_times_square (hE : E.Admits HeadSemantics.real [binomial, finiteSum]) {t : ℝ}
    (ht : 0 < 1 + t) (Φ : ℝ → ℝ)
    (h : HasDerivAt Φ ((1 + t) ^ (1 / 2 : ℝ) * (1 + 2 * t ^ 2 + t ^ 4)) t) :
    HasDerivAt Φ ((1 + t) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ 2) t := by
  have H := rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected_holds_real.2 E hE
  have hd : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update parameters "x" v) rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.body := by
    have hc : ContinuousAt (fun v : ℝ => 1 + v) t := by fun_prop
    filter_upwards [hc.eventually (lt_mem_nhds ht)] with v hv
    have hv₂ : 0 < 1 + v ^ 2 := by positivity
    simp [rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected, rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluated, DefinedWithPowers, evalWithPowers, parameters, PowerExtension.realWithHeads, hv, hv₂]
  have hcond : ∀ c ∈ rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) parameters c := by
    intro c hc
    simp only [rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨trivial, 2, ((FieldInterpretation.real.withHeadInterpretation E).toInt?_eq _ _).2 (by
        norm_num [evalWithPowers, parameters])⟩
    · exact ⟨trivial, trivial, .inl (by
        change ((0 : ℤ) : ℝ) < 2
        norm_num)⟩
  have value := (binomial_expansion_read (InterpretationLaws.realWithHeads E).pow (hE binomial (by simp) _ rfl)
    (hE finiteSum (by simp) _ rfl) (ρ := Function.update parameters "x" t) (u := .var "a")
    (w := .app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (p := "p") (by decide) (by decide)
    (by decide) (N := 2) (by simp [parameters]) trivial
    ⟨trivial, trivial, trivial,
      .inl ⟨rfl, 2, FieldInterpretation.toInt?_cast _ 2, fun h => absurd h (by decide)⟩⟩).2
  have square : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update parameters "x" t) (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) =
        t ^ 2 := by
    change (1 : ℝ) * t ^ ((2 : ℤ) : ℝ) = t ^ 2
    rw [one_mul, Real.rpow_intCast]
    norm_cast
  have := ((H parameters hcond t hd).2 (fun _ => Φ) (by
    intro i hi
    obtain rfl := List.mem_singleton.1 hi
    refine h.congr_deriv ?_
    change _ = (1 + 1 * t) ^ (1 / 2 : ℝ) * evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      (Function.update parameters "x" t) (.binomialExpansion (.var "a")
        (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))) (.var "p"))
    rw [value, square]
    change _ = (1 + 1 * t) ^ (1 / 2 : ℝ) * (1 + t ^ 2) ^ 2
    rw [one_mul]
    ring)).2
  simpa [rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluatedCorrected, rubi01_01_02_07Rule026LinearPowerTimesQuadraticBinomialPowerUnevaluated, evalWithPowers, parameters, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    assignmentWithIntegralValues] using this

end OSRTest.ExpandedFactors

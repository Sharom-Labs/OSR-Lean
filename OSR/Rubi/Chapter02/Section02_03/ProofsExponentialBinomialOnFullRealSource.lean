module

public import OSR.Rubi.Chapter02.Section02_03.StatedConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted.heads : List HeadSemantics := []

abbrev expBinomialRule := rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting

def expBinomialCoefficientMagnitude : Expr := .app2 .add (.app1 .abs (.var "a")) (.app1 .abs (.var "b"))
def expBinomialWeight : Expr :=
  .pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))
def expBinomialBase : Expr :=
  .app2 .add (.var "a") (.app2 .mul (.var "b")
    (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))
def expBinomialMagnitudePower : Expr := .pow expBinomialCoefficientMagnitude (.var "p")
def expBinomialMagnitudeResidual : Expr :=
  .app2 .mul expBinomialWeight (.pow (.app2 .div expBinomialBase expBinomialCoefficientMagnitude) (.var "p"))

/-- Normalize by `|a|+|b|` instead of the signed intercept. This includes
`a=0` and leaves both coefficients' signs in the residual. The scale
cannot vanish on the written source, so no condition is added. -/
def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithMagnitudeNormalization : CalculusRule :=
  { expBinomialRule with
    id := expBinomialRule.id ++ "WithMagnitudeNormalization"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52"
    conditions := [], offCutComplex := []
    result := .app2 .mul expBinomialMagnitudePower (.var "I1")
    integrals := [("I1", expBinomialMagnitudeResidual)] }

private theorem real_positive_normalization {s u p : ℝ} (hs : 0 < s)
    (hu : PowerExtension.real.powDefined u p) :
    PowerExtension.real.powDefined (u / s) p ∧
      PowerExtension.real.pow s p * PowerExtension.real.pow (u / s) p = PowerExtension.real.pow u p := by
  have hsu : s * (u / s) = u := by field_simp
  rcases hu with hu | ⟨hu, k, hk⟩
  · have hd := div_pos hu hs
    refine ⟨.inl hd, ?_⟩
    change s ^ p * (u / s) ^ p = u ^ p
    rw [← Real.mul_rpow hs.le hd.le, hsu]
  · subst p
    refine ⟨.inr ⟨div_ne_zero hu hs.ne', k, rfl⟩, ?_⟩
    rw [PowerDerivativeLaws.real.pow_int, PowerDerivativeLaws.real.pow_int,
      PowerDerivativeLaws.real.pow_int, ← mul_zpow, hsu]

/-- Full real source coverage: every defined original source gives a
defined normalized residual and a genuinely constant multiplier. -/
theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithMagnitudeNormalization_holds_real :
    rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithMagnitudeNormalization.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, by decide⟩ fun env _ t ht => ?_
  let s := |env "a"| + |env "b"|
  let f := fun x : ℝ => PowerExtension.real.pow (env "F") (env "e" * (env "c" + env "d" * x))
  let g := fun x : ℝ => PowerExtension.real.pow (env "G") (env "h" * (env "f" + env "g" * x))
  let u := fun x : ℝ => env "a" + env "b" * f x
  have hsource : ∀ᶠ x in 𝓝 t, DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update env "x" x) expBinomialWeight ∧
        DefinedWithPowers FieldInterpretation.real PowerExtension.real
          (Function.update env "x" x) expBinomialBase ∧ PowerExtension.real.powDefined (u x) (env "p") := by
    simpa [expBinomialRule, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting, expBinomialWeight,
      expBinomialBase, u, f, DefinedWithPowers, evalWithPowers, Function.update, Expr.closed, -eventually_and] using
      (ht.mono fun x hx => (L.evalWithPowers_eq_exprValue_and_defined_iff (Function.update env "x" x)
        expBinomialRule.body).2.2 hx)
  have hs : 0 < s := by
    have hU := L.pow.ne_zero _ _ hsource.self_of_nhds.2.2
    by_contra! hn
    have ha : env "a" = 0 := abs_eq_zero.mp (by dsimp [s] at hn; linarith [abs_nonneg (env "a"), abs_nonneg (env "b")])
    have hb : env "b" = 0 := abs_eq_zero.mp (by dsimp [s] at hn; linarith [abs_nonneg (env "a"), abs_nonneg (env "b")])
    exact hU (by simp [u, ha, hb])
  have hx := hsource.self_of_nhds
  have hres := real_positive_normalization hs hx.2.2
  simp only [AllIntegrandsDefined, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ expBinomialMagnitudeResidual).2.1
    change DefinedWithPowers _ _ _ expBinomialWeight ∧ _
    refine ⟨hx.1, ?_⟩
    have hD : DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" t)
        (.app2 .div expBinomialBase expBinomialCoefficientMagnitude) :=
      ⟨hx.2.1, by trivial, hs.ne'⟩
    exact ⟨hD, by trivial, Or.inr hres.1⟩
  · apply (L.evalWithPowers_eq_exprValue_and_defined_iff _ expBinomialMagnitudePower).2.1
    have hsp : PowerExtension.real.powDefined s (env "p") := .inl hs
    simpa [expBinomialMagnitudePower, expBinomialCoefficientMagnitude, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, Function.update, Expr.closed, s] using hsp
  · have hc := hasDerivAt_const t (PowerExtension.real.pow s (env "p"))
    simpa [expBinomialMagnitudePower, expBinomialCoefficientMagnitude, exprValue, FieldInterpretation.real, Function.update, s] using hc
  · have h := hres.2
    change PowerExtension.real.pow s (env "p") * (g t * PowerExtension.real.pow (u t / s) (env "p")) =
      g t * PowerExtension.real.pow (u t) (env "p")
    rw [mul_comm (g t), ← mul_assoc, h, mul_comm]

/-- The release excludes negative integral orders and positive intercepts.
Over the reals the order test is equivalent to nonintegral or nonnegative. -/
def rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted : CalculusRule :=
  { rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting with
    id := rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:52"
    conditions := [.or (.nint (.var "p")) (.ge (.var "p") (.int 0)), .ge (.int 0) (.var "a")]
    offCutComplex := [] }

private def normalizedFactorSample (k : String) : ℝ :=
  if k = "a" then -1 else if k ∈ ["b", "F", "G"] then 2
  else if k ∈ ["c", "f"] then 0 else if k = "p" then 1 / 2 else 1

private theorem real_half_not_int_cast (k : ℤ) : (1 / 2 : ℝ) ≠ k := by
  intro hk
  have h : (2 : ℝ) * (k : ℝ) = 1 := by rw [← hk]; norm_num
  have h' : (2 : ℤ) * k = 1 := by exact_mod_cast h
  omega

local macro "read_normalization" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted,
    rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting, normalizedFactorSample, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, Function.update, intValue?_eq_some_iff, real_half_not_int_cast, Real.rpow_neg_one])

private theorem normalized_factor_sample_in_source (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).SourceAt rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted
      normalizedFactorSample 0 := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [CoverageReading.real, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted,
      List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;>
      norm_num [CoverageReading.real, normalizedFactorSample, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
        FieldInterpretation.real, PowerExtension.realWithHeads, intValue?_eq_some_iff, real_half_not_int_cast]
  · have C : ContinuousAt (fun z : ℝ => -1 + 2 * (2 : ℝ) ^ z) 0 := by
      exact ((Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt.const_mul 2).const_add (-1)
    have hpos : ∀ᶠ z : ℝ in 𝓝 0, 0 < -1 + 2 * (2 : ℝ) ^ z :=
      C.eventually (Ioi_mem_nhds (by norm_num))
    filter_upwards [hpos] with z hz
    read_normalization [CoverageReading.real, hz]

/-- With `a=-1`, `b=F=G=2`, `p=1/2`, zero offsets, and unit slopes,
the source has a neighborhood of values at zero; the residual takes a
nonintegral power of `-1` there. -/
theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted_not_holds_real :
    ¬ rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let r := rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted
  have H := h.2 E hE
  change r.HoldsOnDomain _ _ _ _ r.body at H
  have hs := normalized_factor_sample_in_source E
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl normalizedFactorSample (0 : ℝ)
    hs.1 hs.2 r.integrals[0] (by simp [r, rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted,
      rubi02_03Rule059ExpTimesPowerOfLinearInExpRewriting]) ?_ H
  · read_normalization [r, CoverageReading.real]

/-- The positive magnitude chart applies at every point of the real release source. -/
theorem rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted_covered_by_variants_real :
    rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingAsPrinted.CoveredByVariants []
      [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithMagnitudeNormalization] .real := by
  refine ⟨by simp, by decide, ?_, ?_⟩
  · exact ⟨.none, normalizedFactorSample, 0, by simp [HeadInterpretation.Admits],
      normalized_factor_sample_in_source _⟩
  · intro E _ env x hx
    exact ⟨_, List.mem_singleton_self _, by simp [rubi02_03Rule059ExpTimesPowerOfLinearInExpRewritingWithMagnitudeNormalization], hx.2⟩

end OSR.Rubi

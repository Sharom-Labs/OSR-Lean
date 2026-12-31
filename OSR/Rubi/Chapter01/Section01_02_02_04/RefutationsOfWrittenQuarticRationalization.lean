module

public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedLocallyConstantFactor
public import OSR.Rubi.Stated.Common
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.PowerIdentities
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Two independent failures in the real quartic rationalization

The written substitution of `x^m` for `(f x)^m` can lose the real power
when `f` and `x` are negative. Independently, the rationalized inverse has
an artificial pole at the reflected root `d-e*x² = 0`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

abbrev quarticRationalization :=
  rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting

/-- The written formula on the release's selectors, without extra domain restrictions. -/
def rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted : CalculusRule :=
  {quarticRationalization with
    id := quarticRationalization.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:107"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m#107"
    conditions := [.nint (.var "p"), .int (.var "q"), .gt (.int 0) (.var "q")]
    excluded := []
    offCutComplex := [] }

abbrev quarticRationalizationPrinted :=
  rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted

private noncomputable def sample (signed : Bool) (k : String) : ℝ :=
  if k = "p" then 1/2 else if k = "q" then -1 else if signed then
    if k = "f" then -1 else if k = "m" then 1/2 else if k = "e" then 2 else 1
  else 1

private theorem half_not_integral : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = 1 := by linarith
  have h' : 2 * k = (1 : ℤ) := by exact_mod_cast h
  omega

local macro "read_quartic_rationalization" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, quarticRationalizationPrinted, quarticRationalization,
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted,
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting,
    sample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.real, intValue?_eq_some_iff, half_not_integral, Expr.closed])

/-- `f=x=-1`, `m=p=1/2`, `q=-1`, `e=2`, and `a=c=d=1` give
an interior source point with a regular reflected denominator. The residual square root of `x` fails. -/
theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := quarticRationalizationPrinted)
    rfl (sample true) (-1) ?_ ?_ _ (List.mem_cons_self ..) ?_ h
  · have hq : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    read_quartic_rationalization [hq]
  · filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
    change x < 0 at hx
    have hfx : 0 < -x := neg_pos.mpr hx
    have hb : 0 < 1+2*x^2 := by positivity
    have hQ : 0 < 1+x^4 := by positivity
    read_quartic_rationalization [hfx, hb, hQ]
  · read_quartic_rationalization [HeadInterpretation.none]

/-- `x=1`, `m=1`, `p=1/2`, `q=-1` and all coefficients one:
`d+e x²` is nonzero while the denominator `d²-e² x⁴` vanishes. -/
theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted_not_holds_real_at_reflected_root :
    ¬ rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  intro h
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := quarticRationalizationPrinted)
    rfl (sample false) 1 ?_ ?_ _ (List.mem_cons_self ..) ?_ h
  · have hq : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    read_quartic_rationalization [hq]
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    change 0 < x at hx
    have hb : 0 < 1+x^2 := by positivity
    have hQ : 0 < 1+x^4 := by positivity
    read_quartic_rationalization [hx, hb, hQ]
  · read_quartic_rationalization [HeadInterpretation.none]

/-- On the real source chart, the unscaled power has a value exactly when
the scale is positive or the monomial order is integral. -/
theorem quartic_rationalization_real_scale_iff {f x m : ℝ}
    (hF : PowerExtension.real.powDefined (f*x) m) :
    PowerExtension.real.powDefined x m ↔ (∃ k : ℤ, m = k) ∨ 0 < f := by
  rw [real_powDefined_iff] at hF ⊢
  constructor
  · intro h
    by_cases hi : ∃ k : ℤ, m = k
    · exact .inl hi
    · have hx := h.resolve_right (fun h => hi h.2)
      have hfx := hF.resolve_right (fun h => hi h.2)
      exact .inr (pos_of_mul_pos_left hfx hx.le)
  · rintro (hi | hf)
    · have hfx : f*x ≠ 0 := hF.elim (fun h => h.ne') And.left
      exact .inr ⟨right_ne_zero_of_mul hfx, hi⟩
    · exact hF.imp (fun h => pos_of_mul_pos_right h hf.le)
        (fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩)

abbrev rationalizationBinomial : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))

/-- Use the reciprocal of the existing binomial directly, and keep the scaled
monomial in the residual. This introduces neither a reflected pole nor an unscaled power. -/
def rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal : CalculusRule :=
  {quarticRationalizationPrinted with
    id := quarticRationalization.id ++ "ByDirectReciprocal"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:107"
    conditions := quarticRationalizationPrinted.conditions
    result := .var "I1"
    integrals := [("I1", .app2 .mul
      (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
        (.pow (.pow rationalizationBinomial (.int (-1))) (.app2 .mul (.int (-1)) (.var "q"))))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))] }

private theorem reciprocal_of_laws {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal.HoldsForIntegrandWithPowers I P rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal.body := by
  refine L.one_integral_reduction_holds fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal, quarticRationalizationPrinted, quarticRationalization,
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted, rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewriting, rationalizationBinomial] at ht ⊢
  read_rule at ht ⊢
  simp only [zpow_neg_one, neg_one_mul] at ht ⊢
  obtain ⟨⟨hm, hb⟩, hp⟩ := ht
  have hi := J.inv _ _ hb
  refine ⟨fun _ => 0, fun _ => 1, 0, by simp, hasDerivAt_const _ _, hasDerivAt_const _ _,
    ⟨⟨hm, L.pow.ne_zero _ _ hb, .inr hi.1⟩, hp⟩, ?_⟩
  simp [hi.2]

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal_holds_real : rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal.HoldsForAllExponents .real :=
  reciprocal_of_laws InterpretationLaws.real (PowerIdentities.realWithHeads .none)

theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal_holds_complex : rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide)
    (reciprocal_of_laws InterpretationLaws.complex (PowerIdentities.complexWithHeads .none))

/-- The direct reciprocal has exactly the source denominator's zeros,
and needs no reflected denominator or extra real power of `x`. -/
theorem rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingAsPrinted.CoveredByVariants [] [rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · refine ⟨.none, sample false, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩
    · have hq : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
      read_quartic_rationalization [CoverageReading.real, hq]
    · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
      change 0 < x at hx
      have hb : 0 < 1+x^2 := by positivity
      have hQ : 0 < 1+x^4 := by positivity
      read_quartic_rationalization [CoverageReading.real, hx, hb, hQ, PowerExtension.realWithHeads]
  · intro E _ env x h
    exact ⟨rubi01_02_02_04Rule107XPowerTimesQuadraticBinomialPowerTimesQuarticBinomialPowerRewritingByDirectReciprocal, by simp, h.1, h.2⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules015To099
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.RealRule
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Negative real scales in the written monomial extraction

With `f=-1`, `m=1/2` and `x=-1`, `(f*x)^m` is regular but the
new residual contains `x^m`. This obstruction does not depend on the
interpretation of the integer-part expression in the coefficient.
-/

namespace OSR.Rubi.WrittenMonomialExtractionAtNegativeScale

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

abbrev r5 := rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting
abbrev r6 := rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting
abbrev r111 := rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting
abbrev r114 := rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting
abbrev v := Expr.var
abbrev z := Expr.int
abbrev mult := Expr.app2 .mul

def source (late tri : Bool) : CalculusRule :=
  if late then (if tri then r114 else r111) else (if tri then r5 else r6)

/-- The release relations, without the extra positivity and integer-part tests. -/
def asPrinted (late tri : Bool) : CalculusRule :=
  let r := source late tri
  {r with
    id := r.id ++ "AsPrinted"
    excluded := []
    offCutReal := []
    conditions := if late then
      if tri then [.eq (v "mn") (mult (z (-1)) (v "n"))]
      else [.eq (v "n2") (mult (z (-2)) (v "mn"))]
      else [.eq (v "n2") (mult (z 2) (v "n")), .nint (v "m")] }

private noncomputable def sample (k : String) : ℝ :=
  if k = "f" then -1 else if k = "m" then 1/2 else if k = "n" then 2
  else if k = "n2" then 4 else if k = "mn" then -2 else 1

/-- On the real source domain, replacing `f*x` with `x` as the base of
this power requires exactly a positive scale or an integral order. -/
theorem real_residual_power_iff {f x m : ℝ} (hF : PowerExtension.real.powDefined (f*x) m) :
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

private theorem half_not_integral : ¬ ∃ k : ℤ, (1 / 2 : ℝ) = k := by
  rintro ⟨k, hk⟩
  have h : (2 : ℝ) * k = 1 := by linarith
  have h' : 2 * k = (1 : ℤ) := by exact_mod_cast h
  omega

local macro "read_negative_monomial" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, asPrinted, source, r5, r6, r111, r114,
    rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewriting,
    rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewriting,
    rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewriting,
    rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewriting,
    sample, v, z, mult, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, Real.rpow_natCast, Real.rpow_intCast,
    intValue?_eq_some_iff, Expr.closed, half_not_integral])

/-- The residual has no real value on the chart where the source uses the positive base `f*x`. -/
theorem as_printed_not_holds_real (late tri : Bool) : ¬ (asPrinted late tri).HoldsForAllExponentsWithHeads [] .real := by
  cases late <;> cases tri <;> intro h
  all_goals
    have hOn := h.2 (HeadInterpretation.none : HeadInterpretation ℝ) (by simp [HeadInterpretation.Admits])
    first
    | refine not_holdsOnDomain_of_reduction_residual_undefined (r := asPrinted false false)
        rfl sample (-1) ?_ ?_ _ (List.mem_cons_self ..) ?_ hOn
    | refine not_holdsOnDomain_of_reduction_residual_undefined (r := asPrinted false true)
        rfl sample (-1) ?_ ?_ _ (List.mem_cons_self ..) ?_ hOn
    | refine not_holdsOnDomain_of_reduction_residual_undefined (r := asPrinted true false)
        rfl sample (-1) ?_ ?_ _ (List.mem_cons_self ..) ?_ hOn
    | refine not_holdsOnDomain_of_reduction_residual_undefined (r := asPrinted true true)
        rfl sample (-1) ?_ ?_ _ (List.mem_cons_self ..) ?_ hOn
  all_goals first
  | (read_negative_monomial [HeadInterpretation.none]; done)
  | (filter_upwards [Iio_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with x hx
     change x < 0 at hx
     have hx0 : x ≠ 0 := ne_of_lt hx
     have hf : 0 < -x := neg_pos.mpr hx
     have hn : 0 < x^2 := sq_pos_of_ne_zero hx0
     have hn2 : 0 < x^4 := by rw [show x^4 = (x^2)^2 by ring]; positivity
     have hmn : 0 < (x^2)⁻¹ := inv_pos.mpr hn
     have hq : 0 < 1+x^2 := by positivity
     have hq' : 0 < 1+(x^2)⁻¹ := by positivity
     have hp : 0 < 1+x^2+x^4 := by positivity
     have hp' : 0 < 1+(x^2)⁻¹+x^2 := by positivity
     have hp'' : 0 < 1+x^4 := by positivity
     have hi1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
     have hi2 : ∃ k : ℤ, (2 : ℝ) = k := ⟨2, by norm_num⟩
     have hi4 : ∃ k : ℤ, (4 : ℝ) = k := ⟨4, by norm_num⟩
     have him : ∃ k : ℤ, (-2 : ℝ) = k := ⟨-2, by norm_num⟩
     have hm : x ^ (-2 : ℝ) = (x^2)⁻¹ := by
       rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num [zpow_neg]
     read_negative_monomial [hx0, hf, hn, hn2, hmn, hq, hq', hp, hp', hp'', hi1, hi2, hi4, him, hm]; done)

end OSR.Rubi.WrittenMonomialExtractionAtNegativeScale

namespace OSR.Rubi

open OSR OSR.Calculus WrittenMonomialExtractionAtNegativeScale

/-- The release's monomial extraction retains its written residual. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted : CalculusRule :=
  {asPrinted false true with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:5"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#5" }

/-- No registered heads are needed to refute the residual at `x=-1`. -/
def rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- With `f=-1`, `m=1/2`, `n=2`, `mn=-2`, `n2=4`, and the remaining coefficients
one, the source is regular near `x=-1` but the printed residual contains `x^(1/2)`. -/
theorem rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule005TwoXPowersTimesTrinomialPowerRewritingAsPrinted.heads .real := as_printed_not_holds_real false true

/-- The release's monomial extraction retains its written residual. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted : CalculusRule :=
  {asPrinted false false with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:6"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#6" }

/-- No registered heads are needed to refute the residual at `x=-1`. -/
def rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- With `f=-1`, `m=1/2`, `n=2`, `mn=-2`, `n2=4`, and the remaining coefficients
one, the source is regular near `x=-1` but the printed residual contains `x^(1/2)`. -/
theorem rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule006TwoXPowersTimesBinomialPowerRewritingAsPrinted.heads .real := as_printed_not_holds_real false false

/-- The release's monomial extraction retains its written residual. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  {asPrinted true false with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:111"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#111" }

/-- No registered heads are needed to refute the residual at `x=-1`. -/
def rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- With `f=-1`, `m=1/2`, `n=2`, `mn=-2`, `n2=4`, and the remaining coefficients
one, the source is regular near `x=-1` but the printed residual contains `x^(1/2)`. -/
theorem rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule111XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := as_printed_not_holds_real true false

/-- The release's monomial extraction retains its written residual. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted : CalculusRule :=
  {asPrinted true true with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:114"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#114" }

/-- No registered heads are needed to refute the residual at `x=-1`. -/
def rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads : List HeadSemantics := []

/-- With `f=-1`, `m=1/2`, `n=2`, `mn=-2`, `n2=4`, and the remaining coefficients
one, the source is regular near `x=-1` but the printed residual contains `x^(1/2)`. -/
theorem rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_03_04Rule114XPowerTimesBinomialPowerTimesPowerOfXPowerSumRewritingAsPrinted.heads .real := as_printed_not_holds_real true true

end OSR.Rubi

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
open OSR.FractionalPower.RealCounterexample Filter Topology

abbrev proportionalAffineTrinomial := rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution

/-- Preserve the release's proportional affine pair and nonidentity substitution. -/
def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted : CalculusRule :=
  { proportionalAffineTrinomial with
    id := proportionalAffineTrinomial.id ++ "AsPrinted"
    conditions := proportionalAffineTrinomial.conditions.take 4 ++
      [.or (.ne (.var "v0") (.int 0)) (.ne (.var "v1") (.int 1))]
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:99"
    provenance := OSR.Rubi.Stated.Common.releaseProvenance
      "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#99" }

private noncomputable def sampleOppositeAffines (k : String) : ℝ :=
  if k = "u0" then 3 else if k = "v0" then -3 else if k = "v1" then -1
  else if k = "m" then 1/2 else if k = "a" ∨ k = "e" then 6
  else if k = "c" then 5 else if k = "n2" then 2 else 1

local macro "read_opposite_affines" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, proportionalAffineTrinomial,
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution,
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted,
    sampleOppositeAffines, List.take, Function.update, FieldInterpretation.real, PowerExtension.real,
    Real.rpow_natCast, intValue?_eq_some_iff, Expr.closed])

private theorem opposite_affines_conditions :
    ∀ c ∈ rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.conditions,
      ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real sampleOppositeAffines c := by
  read_opposite_affines [List.nil_append]

private theorem opposite_affines_body :
    ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real
      (Function.update sampleOppositeAffines "x" x) rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.body := by
  filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
  change 0 < x at hx
  have hu : 0 < 3+x := by linarith
  have hv : -3-x ≠ 0 := by linarith
  have hd : 1+6*(-3-x) ≠ 0 := by linarith
  have ha : 0 < 6+5*(-3-x)^2 := by positivity
  have h1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
  have h2 : ∃ k : ℤ, (2 : ℝ) = k := ⟨2, by norm_num⟩
  simp only [sub_eq_add_neg] at hv hd ha
  read_opposite_affines [ hu, hv, hd, ha, h1, h2, sub_eq_add_neg]

/-- At `x=1`, the source uses `u=3+x=4` and `m=1/2`. The written substitution
uses `v=-3-x=-4`, at which the residual's half power has no real value. -/
theorem rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let r := rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl sampleOppositeAffines 1 ?_ ?_
    _ (List.mem_cons_self ..) ?_
  · exact opposite_affines_conditions
  · exact opposite_affines_body
  · read_opposite_affines [r, WrittenMonomialExtractionAtNegativeScale.half_not_integral]


/-! Keep the affine scale inside its power.  With `y = v₀ + v₁ x`,
`(u₀ + u₁ x)^m` has the same base as `((u₁/v₁)y)^m`, including
when the scale is negative.  The only factor moved outside the
integral is the reciprocal Jacobian. -/

namespace ProportionalAffinePullback

abbrev amul := Expr.app2 .mul
abbrev aadd := Expr.app2 .add
abbrev av := Expr.var
abbrev az := Expr.int
abbrev ainv (e : Expr) := Expr.pow e (az (-1))
abbrev affineBalance : Condition :=
  .eq (amul (av "u0") (av "v1")) (amul (av "u1") (av "v0"))
abbrev affineSlope : Condition := .ne (av "v1") (az 0)
abbrev affinePullback : Expr := amul (amul (av "u1") (ainv (av "v1"))) (av "x")
abbrev affineResidual : Expr :=
  amul (amul (.pow affinePullback (av "m"))
    (.pow (aadd (av "d") (amul (av "e") (.pow (av "x") (av "n")))) (av "q")))
    (.pow (aadd (av "a") (amul (av "c") (.pow (av "x") (av "n2")))) (av "p"))

end ProportionalAffinePullback

open ProportionalAffinePullback

/-- Carry the scale with the base and retain the literal orders in the residual. -/
def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale : CalculusRule :=
  { rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted with
    id := proportionalAffineTrinomial.id ++ "KeepingTheAffineScale"
    conditions := [affineBalance, affineSlope]
    result := amul (ainv (av "v1")) (av "I1")
    integrals := [("I1", affineResidual)] }

theorem rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale_holds_real :
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale.HoldsForAllExponents .real := by
  refine substitutionHoldsForAllExponents_of_constant_factor (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hb := hc affineBalance (List.mem_cons_self ..)
  have hs := hc affineSlope (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hb hs
  refine ⟨(env "v1")⁻¹, fun x => env "v0" + env "v1" * x, fun x hx => ?_⟩
  have he : env "u1" * (env "v1")⁻¹ * (env "v0" + env "v1" * x) = env "u0" + env "u1" * x := by
    field_simp [hs]
    linear_combination -hb
  have hd : HasStrictDerivAt (fun x => env "v0" + env "v1" * x) (env "v1") x := by
    simpa using ((hasStrictDerivAt_id x).const_mul (env "v1")).const_add (env "v0")
  simp [DefinedWithPowers, evalWithPowers, Function.update, PowerExtension.real, Real.rpow_neg_one,
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale,
    proportionalAffineTrinomial, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted,
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution, he, hs] at hx ⊢
  refine ⟨?_, hx, env "v1", by simpa using hd, hs, ?_⟩
  · intro E hE _
    rw [hE "v1" (by decide) (by decide)]
    exact ⟨Or.inl hs, rfl⟩
  · field_simp [hs]

def rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.heads : List OSR.HeadSemantics := []

theorem rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted_covered_by_variants_real :
    rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.CoveredByVariants rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.heads [rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale] .real := by
  refine ⟨by simp, ?_, ?_, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · exact ⟨.none, sampleOppositeAffines, 1, by simp [HeadInterpretation.Admits, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted.heads],
      opposite_affines_conditions, opposite_affines_body⟩
  · intro E _ env x h
    refine ⟨rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale, by simp, ?_, h.2⟩
    intro test ht
    have ht' : test = affineBalance ∨ test = affineSlope := by
      simpa [rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionKeepingTheAffineScale, List.mem_cons, List.mem_nil_iff, or_false] using ht
    rcases ht' with rfl | rfl <;> exact h.1 _ (by simp [rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitutionAsPrinted,
      proportionalAffineTrinomial, rubi01_02_03_04Rule099LinearPowerTimesTwoPowersOfBinomialInLinearSubstitution, affineBalance, affineSlope])

end OSR.Rubi

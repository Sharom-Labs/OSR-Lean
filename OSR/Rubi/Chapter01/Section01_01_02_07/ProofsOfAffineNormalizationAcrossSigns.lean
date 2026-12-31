module

public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules024To048
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# Real affine normalization when the intercept has either sign

The printed rewrites normalizeAffine an affine base by its intercept. A positive
source base can become negative, or a negative affine factor of a positive
quadratic can be exposed. The replacement instead normalizes only the affine
weight by a positive scale and leaves the quadratic power intact.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace SignedAffineNormalization
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev exprSq (e : Expr) := Expr.pow e (.int 2)
abbrev exprInv (e : Expr) := Expr.pow e (.int (-1))
abbrev nz (s : String) := Condition.ne (v s) (.int 0)
abbrev k := Expr.fn "k" (.args [v "n"])
abbrev freeP := Expr.fn "p" (.args [v "x"])
abbrev affine := add (v "c") (mul (v "d") (v "x"))
abbrev quadratic := add (v "a") (mul (v "b") (exprSq (v "x")))
abbrev balanced : Condition := .eq (add (mul (v "b") (exprSq (v "c"))) (mul (v "a") (exprSq (v "d")))) (.int 0)
abbrev ordered (positive : Bool) : Condition := if positive then .gt (v "a") (.int 0) else .ge (.int 0) (v "a")
abbrev written22or23 (positive : Bool) : List Condition :=
  [balanced, .or (.int (v "n")) (.gt (v "c") (.int 0)), ordered positive,
    .or (.nint (v "n")) (.nint (mul (.int 3) (v "p"))),
    .or (.nint (v "n")) (.nint (mul (.int 4) (v "p"))),
    nz "a", nz "b", nz "c", nz "d", nz "n", nz "p"]
abbrev written24 : List Condition :=
  [balanced, .nint (v "n"), .ge (.int 0) (v "c"), nz "c", nz "d", nz "n", nz "a", nz "b", .int k]
abbrev asPrinted (r : CalculusRule) (cs : List Condition) : CalculusRule :=
  { r with id := r.id ++ "AsPrinted", offCutComplex := [], offCutReal := [], excluded := [], conditions := cs }

abbrev scale := add (.app1 .abs (v "c")) (.app1 .abs (v "d"))
abbrev normalizedResidual (p : Expr) : Expr :=
  mul (.pow (mul affine (exprInv scale)) (v "n")) (.pow quadratic p)
abbrev normalizeAffine (r : CalculusRule) (p : Expr) (cs : List Condition) : CalculusRule :=
  { r with
    id := r.id ++ "WithPositiveAffineScale", offCutComplex := [], offCutReal := [], excluded := [], conditions := cs,
    result := mul (.pow scale (v "n")) (v "I1"), integrals := [("I1", normalizedResidual p)],
    description := "Normalize the affine weight by the sum of coefficient magnitudes" }

theorem not_between_ints {z : ℝ} (hz : 0 < z) (h1 : z < 1) : ¬ ∃ j : ℤ, z = j := by
  rintro ⟨j, rfl⟩
  have hj : (0 : ℤ) < j := by exact_mod_cast hz
  have hj' : j < (1 : ℤ) := by exact_mod_cast h1
  omega

theorem not_between_one_and_two {z : ℝ} (hz : 1 < z) (h2 : z < 2) : ¬ ∃ j : ℤ, z = j := by
  rintro ⟨j, rfl⟩
  have hj : (1 : ℤ) < j := by exact_mod_cast hz
  have hj' : j < (2 : ℤ) := by exact_mod_cast h2
  omega

def sample (a n : ℝ) : String → ℝ := fun s =>
  if s = "a" then a else if s = "b" then -a else if s = "c" then -1
  else if s = "n" then n else if s = "p" then 1/5 else 1

def witnessHeads : HeadInterpretation ℝ :=
  { HeadInterpretation.none with
    fn := fun f _ => if f = "p" then 1 else 0,
    fnDefined := fun f _ => f = "p" ∨ f = "k" }

theorem near_zero : ∀ᶠ x : ℝ in 𝓝 0, -1 + x < 0 ∧ 0 < 1 + -1*x^2 := by
  exact ((show ContinuousAt (fun x : ℝ => -1+x) 0 by fun_prop).eventually (gt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => 1 + -1*x^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

theorem near_two : ∀ᶠ x : ℝ in 𝓝 2, 0 < -1+x ∧ 0 < -1+1*x^2 := by
  exact ((show ContinuousAt (fun x : ℝ => -1+x) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => -1+1*x^2) 2 by fun_prop).eventually (lt_mem_nhds (by norm_num)))

end SignedAffineNormalization

open SignedAffineNormalization


local macro "signed_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, asPrinted, written22or23, written24, balanced, ordered, sample, v, add, mul, exprSq, k,
    nz, witnessHeads, Expr.args, Function.update, List.head!, HeadInterpretation.none,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, intValue?_eq_some_iff])

/-- The literal release tests and result, before adding a real sign guard. -/
def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting (written22or23 true)

def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The printed residual takes a fifth root of the negative affine factor. -/
theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  intro h
  have h3 := not_between_ints (z := 3/5) (by norm_num) (by norm_num)
  have h4 := not_between_ints (z := 4/5) (by norm_num) (by norm_num)
  have hp := not_between_ints (z := 1/5) (by norm_num) (by norm_num)
  let r := asPrinted rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting (written22or23 true)
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample 1 1) 0 ?_ ?_
    r.integrals.head! (by simp [r, asPrinted, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, List.head!]) ?_ (h.2 witnessHeads (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads]))
  · signed_values [r, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, h3, h4]
  · filter_upwards [near_zero] with x hx
    signed_values [r, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1.ne, hx.2]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inl (by rw [abs_lt]; constructor <;> nlinarith [hx.2])⟩
  · signed_values [r, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, hp]

/-- The literal release tests and result, before adding a real sign guard. -/
def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting (written22or23 false)

def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The normalized affine weight has base `-1` and order `6/5`. -/
theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  intro h
  have h3 := not_between_ints (z := 3/5) (by norm_num) (by norm_num)
  have h4 := not_between_ints (z := 4/5) (by norm_num) (by norm_num)
  have hp := not_between_one_and_two (z := 6/5) (by norm_num) (by norm_num)
  let r := asPrinted rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting (written22or23 false)
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample (-1) 1) 2 ?_ ?_
    r.integrals.head! (by simp [r, asPrinted, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, List.head!]) ?_ (h.2 witnessHeads (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads]))
  · signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, h3, h4]
  · filter_upwards [near_two] with x hx
    signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1, hx.2]
    exact Or.inl (by linarith [le_abs_self x, hx.1])
  · signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, hp]

/-- Positive intercept alone does not rescue #23: on the opposite exterior
component both displayed affine factors are negative. -/
theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_positive_intercept_not_holds_real :
    ¬ (asPrinted rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting (.gt (v "c") (.int 0) :: written22or23 false)).HoldsForAllExponentsWithHeads [] .real := by
  intro h
  have h3 := not_between_ints (z := 3/5) (by norm_num) (by norm_num)
  have h4 := not_between_ints (z := 4/5) (by norm_num) (by norm_num)
  have hp := not_between_one_and_two (z := 6/5) (by norm_num) (by norm_num)
  let env := Function.update (sample (-1) 1) "c" 1
  let r := asPrinted rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting (.gt (v "c") (.int 0) :: written22or23 false)
  have hn : ∀ᶠ x : ℝ in 𝓝 (-2), 1+x < 0 ∧ 0 < -1+1*x^2 :=
    ((show ContinuousAt (fun x : ℝ => 1+x) (-2) by fun_prop).eventually (gt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun x : ℝ => -1+1*x^2) (-2) by fun_prop).eventually (lt_mem_nhds (by norm_num)))
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-2) ?_ ?_
    r.integrals.head! (by simp [r, asPrinted, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, List.head!]) ?_ (h.2 witnessHeads (by simp [HeadInterpretation.Admits]))
  · signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, env, h3, h4]
  · filter_upwards [hn] with x hx
    signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, env, hx.1.ne, hx.2]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inl (by linarith [neg_le_abs x, hx.1])⟩
  · signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, env, hp]

/-- The literal release tests and result, before adding a real sign guard. -/
def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  asPrinted rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting written24

def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The same negative base occurs with noninteger order and negative intercept. -/
theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  intro h
  have hn := not_between_ints (z := 1/2) (by norm_num) (by norm_num)
  let r := asPrinted rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting written24
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl (sample (-1) (1/2)) 2 ?_ ?_
    r.integrals.head! (by simp [r, asPrinted, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, List.head!]) ?_ (h.2 witnessHeads (by simp [HeadInterpretation.Admits, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads]))
  · signed_values [r, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, hn]
  · filter_upwards [near_two] with x hx
    signed_values [r, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1, hx.2]
    exact Or.inl (by linarith [le_abs_self x, hx.1])
  · signed_values [r, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, hn]

/-- Keep the quadratic power and split a strictly positive scale out of the
source affine weight. The proof uses no restriction on the quadratic order. -/
theorem signed_affine_normalization_holds_real (r : CalculusRule) (p : Expr) (cs : List Condition)
    (hx : r.x = "x") (hs : r.shape = .antiderivRec)
    (hb : r.body = mul (.pow affine (v "n")) (.pow quadratic p)) :
    (normalizeAffine r p cs).HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hh : ReductionHoldsForAllExponents I P "x" cs r.body
      (mul (.pow scale (v "n")) (v "I1")) [("I1", normalizedResidual p)] := by
    rw [hb]
    refine L.one_integral_reduction_holds fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [normalizedResidual, scale, affine, quadratic, v, mul, add, exprSq, exprInv] at ht ⊢
    read_rule at ht ⊢
    obtain ⟨ha, hQ⟩ := ht
    let c := env "c"
    let d := env "d"
    let n := env "n"
    let u := c+d*t
    let K := |c|+|d|
    have hu : P.powDefined u n := ha
    have hK : 0 < K := by
      by_contra! h0
      have hc : |c| = 0 := by have := abs_nonneg d; have := abs_nonneg c; dsimp [K] at h0; linarith
      have hd : |d| = 0 := by have := abs_nonneg d; have := abs_nonneg c; dsimp [K] at h0; linarith
      exact (L.pow.ne_zero _ _ hu) (by simp [u, abs_eq_zero.mp hc, abs_eq_zero.mp hd])
    have he : K*(u*K⁻¹) = u := by field_simp [hK.ne']
    have hP : P.powDefined (K*(u*K⁻¹)) n := by rwa [he]
    have hPK := (PositiveFactor.realWithHeads E).defined K n hK
    have hN := (PositiveFactor.realWithHeads E).cancel K _ n hK hP
    have hv := (L.alg.mul_base K _ n (.inr hK) hP hN).2
    rw [he] at hv
    refine ⟨fun _ => 0, fun _ => P.pow K n, 0, fun _ _ => by simp [P, K, c, d, n, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real],
      hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · exact ⟨⟨⟨⟨trivial, trivial⟩, hK.ne'⟩, hN⟩, hQ⟩
    · exact ⟨⟨trivial, trivial⟩, hPK⟩
    · change 0 + P.pow K n * (P.pow (u * K⁻¹) n * _) = P.pow u n * _
      rw [zero_add, ← mul_assoc, ← hv]
  simpa only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.HoldsOnDomain, normalizeAffine, hx, hs, undefinedOnBranchCutsOf, undefinedAtZerosOf] using hh

def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale : CalculusRule :=
  normalizeAffine rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting (v "p") (written22or23 true)

def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale : CalculusRule :=
  normalizeAffine rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting (v "p") (written22or23 false)

def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale : CalculusRule :=
  normalizeAffine rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting freeP written24

def rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale_holds_real :
    rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads .real :=
  signed_affine_normalization_holds_real rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting _ _ rfl rfl rfl

def rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale_holds_real :
    rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads .real :=
  signed_affine_normalization_holds_real rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting _ _ rfl rfl rfl

def rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads : List HeadSemantics := []

theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale_holds_real :
    rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale.heads .real :=
  signed_affine_normalization_holds_real rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting _ _ rfl rfl rfl

/-- Positive-scale normalization works at every written real source point. -/
theorem rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale] .real := by
  let r := rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  have h3 := not_between_ints (z := 3/5) (by norm_num) (by norm_num)
  have h4 := not_between_ints (z := 4/5) (by norm_num) (by norm_num)
  refine ⟨by simp, ?_, ⟨witnessHeads, sample 1 1, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    signed_values [r, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, h3, h4]
  · simp only [CoverageReading.real]
    filter_upwards [near_zero] with x hx
    signed_values [r, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule022LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1.ne, hx.2]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inl (by rw [abs_lt]; constructor <;> nlinarith [hx.2])⟩
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- Positive-scale normalization works at every written real source point. -/
theorem rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale] .real := by
  let r := rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  have h3 := not_between_ints (z := 3/5) (by norm_num) (by norm_num)
  have h4 := not_between_ints (z := 4/5) (by norm_num) (by norm_num)
  refine ⟨by simp, ?_, ⟨witnessHeads, sample (-1) 1, 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, h3, h4]
  · simp only [CoverageReading.real]
    filter_upwards [near_two] with x hx
    signed_values [r, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule023LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1, hx.2]
    exact Or.inl (by linarith [le_abs_self x, hx.1])
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- Positive-scale normalization works at every written real source point. -/
theorem rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingWithPositiveAffineScale] .real := by
  let r := rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  have hn := not_between_ints (z := 1/2) (by norm_num) (by norm_num)
  refine ⟨by simp, ?_, ⟨witnessHeads, sample (-1) (1/2), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    signed_values [r, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, hn]
  · simp only [CoverageReading.real]
    filter_upwards [near_two] with x hx
    signed_values [r, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_07Rule024LinearPowerTimesQuadraticBinomialPowerRewriting, hx.1, hx.2]
    exact Or.inl (by linarith [le_abs_self x, hx.1])
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi

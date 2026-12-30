module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsOfWrittenConstantRoots -- shake: keep (export finds the written counterexample and complex proof)
public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsQuadraticWrittenRootFactors
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedUnreleasedRule130AndVersion4_16Rule125
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # The real affine-over-quadratic primitive when the roots are nonreal

Complete the square in `Q = a + b x + c x²`. The real primitive is a
logarithm of `Q²` plus an arctangent with real scale `√(4ac-b²)`.
Using `Q²` accommodates either sign of the quadratic, and the single
strict discriminant test ensures both stationary denominators are
nonzero. The binomial is the same proof with `b = 0`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

namespace AffineOverQuadraticNegativeDiscriminant

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev div := Expr.app2 .div
abbrev squareExpr (u : Expr) := Expr.pow u (z 2)
abbrev a := v "a"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev x := v "x"
abbrev linearCoefficient (full : Bool) := if full then v "b" else z 0
abbrev q (full : Bool) :=
  if full then add (add a (mul (linearCoefficient true) x)) (mul c (squareExpr x)) else add a (mul c (squareExpr x))
abbrev discriminant (full : Bool) := add (squareExpr (linearCoefficient full)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev negDiscr (full : Bool) : Condition := .gt (z 0) (discriminant full)
abbrev scale (full : Bool) := Expr.app2 .root (mul (z (-1)) (discriminant full)) (z 2)
abbrev center (full : Bool) := add (linearCoefficient full) (mul (mul (z 2) c) x)
abbrev residue (full : Bool) := add (mul (mul (z 2) c) d) (mul (mul (z (-1)) (linearCoefficient full)) e)
abbrev primitive (full : Bool) := add
  (mul (div e (mul (z 4) c)) (Expr.app1 .ln (squareExpr (q full))))
  (mul (div (residue full) (mul c (scale full))) (Expr.app1 .arctan (div (center full) (scale full))))

end AffineOverQuadraticNegativeDiscriminant

open AffineOverQuadraticNegativeDiscriminant

private theorem c_ne_zero {a b c : ℝ} (h : b^2 + -1*4*a*c < 0) : c ≠ 0 := by
  intro hc
  rw [hc, mul_zero, add_zero] at h
  exact (not_lt_of_ge (sq_nonneg b)) h

private theorem q_ne_zero {a b c : ℝ} (h : b^2 + -1*4*a*c < 0) (t : ℝ) :
    a+b*t+c*t^2 ≠ 0 := by
  intro hz
  have he : (b+2*c*t)^2 = b^2 + -1*4*a*c + 4*c*(a+b*t+c*t^2) := by ring
  rw [hz, mul_zero, add_zero] at he
  exact (not_lt_of_ge (he ▸ sq_nonneg (b+2*c*t))) h

private theorem real_primitive (a b c d e t : ℝ) (h : b^2 + -1*4*a*c < 0) :
    HasDerivAt (fun t : ℝ =>
      e/(4*c) * Real.log ((a+b*t+c*t^2)^2) +
      (2*c*d + -1*b*e)/(c * √(-1*(b^2 + -1*4*a*c))) *
        Real.arctan ((b+2*c*t)/√(-1*(b^2 + -1*4*a*c))))
      ((d+e*t)*(a+b*t+c*t^2)⁻¹) t := by
  let Q (t : ℝ) := a+b*t+c*t^2
  let R := √(-1*(b^2 + -1*4*a*c))
  have hc := c_ne_zero h
  have hQ : Q t ≠ 0 := q_ne_zero h t
  have hp : 0 < -1*(b^2 + -1*4*a*c) := by linarith
  have hR : R ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hR2 : R^2 = -1*(b^2 + -1*4*a*c) := Real.sq_sqrt hp.le
  have hD : HasDerivAt Q (b+2*c*t) t := by
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add (((hasDerivAt_id' t).pow 2).const_mul c) using 1
    ring
  have hZ : HasDerivAt (fun t : ℝ => (b+2*c*t)/R) ((2*c)/R) t := by
    simpa using (((hasDerivAt_id' t).const_mul (2*c)).const_add b).div_const R
  have hLog := ((Real.hasDerivAt_log (pow_ne_zero 2 hQ)).comp t (hD.pow 2)).const_mul (e/(4*c))
  have hTan := ((Real.hasDerivAt_arctan' _).comp t hZ).const_mul ((2*c*d + -1*b*e)/(c*R))
  have hNorm : 1+((b+2*c*t)/R)^2 = (4*c*Q t)/(R^2) := by
    field_simp [hR]
    dsimp [Q]
    linear_combination hR2
  change HasDerivAt _ ((d+e*t)*(Q t)⁻¹) t
  convert hLog.add hTan using 1
  · rfl
  · rw [hNorm]
    field_simp [hc, hQ, hR]; ring

local macro "read_as_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| real_defined [$ts,*, primitive, center, residue, scale, negDiscr, discriminant,
    q, a, linearCoefficient, c, d, e, x, squareExpr, v, z, add, mul, div, FieldInterpretation.real,
    intValue?_eq_some_iff, Function.update] $[$loc]?)

/-- A real elementary formula when the discriminant is negative. -/
def rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant : CalculusRule :=
  { rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion with
    id := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion.id ++ "AtNegativeDiscriminant"
    shape := .antideriv
    result := primitive true
    conditions := [negDiscr true]
    integrals := [] }

theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant_holds_real : rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant.HoldsForAllExponents .real := by
  intro env hc t _
  have h := hc (negDiscr true) (by simp [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant])
  have hΔ : (env "b" : ℝ)^2 + -1*4*env "a"*env "c" < 0 := by
    have hh := h.2.2
    read_as_real [zero_add] at hh
    simpa using hh
  have hC := c_ne_zero hΔ
  have hr : 0 < √(-1*((env "b" : ℝ)^2 + -1*4*env "a"*env "c")) :=
    Real.sqrt_pos.2 (by linarith)
  refine ⟨.of_forall fun u => ?_, ?_⟩
  · have hQ := q_ne_zero hΔ u
    have hs : 0 < (env "a" + (env "b" : ℝ)*u + env "c"*u^2)^2 := sq_pos_of_ne_zero hQ
    read_as_real [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, hC, hs]
    norm_num at hr hs hΔ ⊢
    have hn : √(4 * env "a" * env "c" + -(env "b" ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    repeat' apply And.intro
    all_goals first | assumption | linarith
  · have hP := real_primitive (env "a") (env "b") (env "c") (env "d") (env "e") t hΔ
    read_as_real [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion] at hP ⊢
    exact hP

/-- A real elementary formula when the discriminant is negative. -/
def rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant : CalculusRule :=
  { rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion with
    id := rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion.id ++ "AtNegativeDiscriminant"
    shape := .antideriv
    result := primitive false
    conditions := [negDiscr false]
    integrals := [] }

theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant_holds_real : rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant.HoldsForAllExponents .real := by
  intro env hc t _
  have h := hc (negDiscr false) (by simp [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant])
  have hΔ : (0 : ℝ)^2 + -1*4*env "a"*env "c" < 0 := by
    have hh := h.2.2
    read_as_real [zero_add] at hh
    simpa using hh
  have hC := c_ne_zero hΔ
  have hr : 0 < √(-1*((0 : ℝ)^2 + -1*4*env "a"*env "c")) :=
    Real.sqrt_pos.2 (by linarith)
  refine ⟨.of_forall fun u => ?_, ?_⟩
  · have hQ := q_ne_zero hΔ u
    have hs : 0 < (env "a" + (0 : ℝ)*u + env "c"*u^2)^2 := sq_pos_of_ne_zero hQ
    read_as_real [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, hC, hs]
    norm_num at hr hs hΔ ⊢
    have hn : √(4 * env "a" * env "c") ≠ 0 := (Real.sqrt_pos.2 hr).ne'
    repeat' apply And.intro
    all_goals first | assumption | linarith
  · have hP := real_primitive (env "a") (0) (env "c") (env "d") (env "e") t hΔ
    read_as_real [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion] at hP ⊢
    exact hP


private theorem positive_q_near : ∀ᶠ t : ℝ in 𝓝 1, 0 < 1 + t + t^2 := by
  have h : ContinuousAt (fun t : ℝ => 1 + t + t^2) 1 := by fun_prop
  exact h.eventually (lt_mem_nhds (by norm_num))

/-- With the registered written conditions, the first residual can require an undefined real root. -/
theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion_not_holds_real : ¬ rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion.HoldsForAllExponents .real := by
  let r := rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env 1 ?_ ?_ (r.integrals.head!) ?_ ?_
  · read_as_real [r, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, env]
  · filter_upwards [positive_q_near] with t ht
    read_as_real [r, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, env, ht, ht.ne']
  · exact List.mem_cons_self ..
  · read_as_real [r, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, env, List.head!, PowerExtension.real]

/-- The discriminant split covers every locally defined source under the registered written conditions. -/
theorem rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion [] [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots] .real := by
  refine ⟨by simp, ?_, ⟨.none, (fun _ => (1 : ℝ)), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [positive_q_near] with t ht
    read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ht, ht.ne']
  · intro E _ env t h
    let delta := (env "b" : ℝ)^2 + -1*4*env "a"*env "c"
    have hc := h.1 (.ne c (z 0)) (by simp [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])
    have hC : env "c" ≠ 0 := by simpa [a, c, v, z, evalWithPowers] using hc.2.2
    have ha := h.1 (.ne (discriminant true) (z 0)) (by simp [rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])
    have hn : delta ≠ 0 := by
      have h := ha.2.2
      read_as_real [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads] at h
      simpa [delta, neg_mul] using h
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionAtNegativeDiscriminant, by simp, ?_, h.2⟩
      intro k hk
      have hk' : k = negDiscr true := List.mem_singleton.1 hk
      subst k
      read_as_real [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        show (env "b" : ℝ)^2 + -1*4*env "a"*env "c" < 0 from hneg]
      dsimp [delta] at hneg
      linarith
    · refine ⟨rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots, by simp, ?_, h.2⟩
      have hp := Real.sqrt_pos.2 hpos
      read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule129LinearOverQuadraticExpansionWithDistinctDefinedRoots, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        delta, hC, hpos.le, hp.ne']
      have hp₀ : 0 < env "b" ^ 2 + -(4 * env "a" * env "c") := by simpa [delta, neg_mul] using hpos
      exact ⟨by linarith, (Real.sqrt_pos.2 hp₀).ne'⟩

/-- The discriminant split covers every locally defined source under the registered written conditions. -/
theorem rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion [] [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients] .real := by
  refine ⟨by simp, ?_, ⟨.none, (fun _ => (1 : ℝ)), 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · refine .of_forall fun t => ?_
    have hq : (0 : ℝ) < 1 + t^2 := by nlinarith [sq_nonneg t]
    read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, hq, hq.ne']
  · intro E _ env t h
    let delta := (0 : ℝ)^2 + -1*4*env "a"*env "c"
    have hc := h.1 (.ne c (z 0)) (by simp [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])
    have hC : env "c" ≠ 0 := by simpa [a, c, v, z, evalWithPowers] using hc.2.2
    have ha := h.1 (.ne a (z 0)) (by simp [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])
    have hn : delta ≠ 0 := by
      have hA : env "a" ≠ 0 := by simpa [a, c, v, z, evalWithPowers] using ha.2.2
      simpa [delta] using mul_ne_zero (mul_ne_zero (by norm_num : (-4 : ℝ) ≠ 0) hA) hC
    rcases lt_or_gt_of_ne hn with hneg | hpos
    · refine ⟨rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAtNegativeDiscriminant, by simp, ?_, h.2⟩
      intro k hk
      have hk' : k = negDiscr false := List.mem_singleton.1 hk
      subst k
      read_as_real [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        show (0 : ℝ)^2 + -1*4*env "a"*env "c" < 0 from hneg]
      dsimp [delta] at hneg
      linarith
    · refine ⟨rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients, by simp, ?_, h.2⟩
      have hp := Real.sqrt_pos.2 hpos
      have hp' : 0 < -1 * env "a" * env "c" := by dsimp [delta] at hpos; nlinarith
      have hd := (h.1 (.ne d (z 0)) (by simp [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])).2.2
      have he := (h.1 (.ne e (z 0)) (by simp [rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansion, discriminant, linearCoefficient, squareExpr, a, c, d, e, v, z, mul, add])).2.2
      have hA : env "a" ≠ 0 := by simpa [a, v, z, evalWithPowers] using ha.2.2
      have hD : env "d" ≠ 0 := by simpa [d, v, z, evalWithPowers] using hd
      have hE : env "e" ≠ 0 := by simpa [e, v, z, evalWithPowers] using he
      have hs : 0 < -(env "a" * env "c") := by simpa [neg_mul] using hp'
      read_as_real [CoverageReading.real, rubi01_02_01_02UnreleasedRule130LinearOverQuadraticBinomialExpansionAnyCoefficients, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        hC, hA, hD, hE, (Real.sqrt_pos.2 hs).ne']
      linarith

end OSR.Rubi

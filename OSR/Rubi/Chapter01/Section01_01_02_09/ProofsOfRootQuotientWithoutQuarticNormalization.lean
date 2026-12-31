module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules091To116WithPowersOfLinear
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.HalfRoot
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # A square-root quotient without dividing the residual by its constant term -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace RootQuotientAtWrittenScale
abbrev v := Expr.var
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev x := v "x"
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev sq (u : Expr) := Expr.pow u (.int 2)
abbrev inv (u : Expr) := Expr.pow u (.int (-1))
abbrev root (u : Expr) := Expr.app2 .root u (.int 2)
abbrev nz (u : Expr) := Condition.ne u (.int 0)
abbrev delta := add (mul d e) (mul (mul (.int (-1)) c) f)
abbrev linear := add c (mul d x)
abbrev quadratic := add a (mul b (sq x))
abbrev constantCoeff := add (mul b (sq e)) (mul a (sq f))
abbrev middleCoeff := add (mul (mul (mul (.int 2) b) c) e) (mul (mul (mul (.int 2) a) d) f)
abbrev leadingCoeff := add (mul b (sq c)) (mul a (sq d))
abbrev poly := add (add constantCoeff (mul (mul (.int (-1)) middleCoeff) (sq x))) (mul leadingCoeff (.pow x (.int 4)))
abbrev ratioDen := add (sq c) (sq d)
abbrev ratio := mul (add (mul c e) (mul d f)) (inv ratioDen)
abbrev factor := mul (mul (mul (.int (-2)) linear) (root (mul (mul (sq delta) quadratic) (inv (sq linear))))) (inv (mul delta (root quadratic)))
abbrev written : List Condition := []

def sample (b0 f0 : ℝ) : String → ℝ := fun k => if k = "b" then b0 else if k = "f" then f0 else 1

theorem source_near_zero (b0 f0 : ℝ) : ∀ᶠ u : ℝ in 𝓝 0, 0 < 1+u ∧ 0 < 1+f0*u ∧ 0 < 1+b0*u^2 :=
  ((show ContinuousAt (fun u : ℝ => 1+u) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    (((show ContinuousAt (fun u : ℝ => 1+f0*u) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))).and
    ((show ContinuousAt (fun u : ℝ => 1+b0*u^2) 0 by fun_prop).eventually (lt_mem_nhds (by norm_num))))

/-- The printed normalization is available at a regular point exactly when
the quartic's constant coefficient is positive, provided `δ ≠ 0`. -/
theorem written_radical_iff {δ q L n : ℝ} (hδ : δ ≠ 0) (hq : 0 < q) (hL : L ≠ 0) :
    n ≠ 0 ∧ 0 < δ^2*q / (n*L^2) ↔ 0 < n := by
  have hnum : 0 < δ^2*q := by positivity
  have hden : 0 < L^2 := by positivity
  constructor
  · rintro ⟨_, h⟩
    by_contra! hn
    exact (not_lt_of_ge (div_nonpos_of_nonneg_of_nonpos hnum.le (mul_nonpos_of_nonpos_of_nonneg hn hden.le))) h
  · intro hn
    exact ⟨hn.ne', div_pos hnum (mul_pos hn hden)⟩

end RootQuotientAtWrittenScale

open RootQuotientAtWrittenScale

def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution with
    id := (rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution).id ++ "AsPrinted", offCutComplex := [], conditions := written }


def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads : List HeadSemantics := []

local macro "quotient_values" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  norm_num [$ts,*, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, written, nz, a, b, d, f, v, sample, Function.update, List.head!,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    substitutedValueAtWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, Real.rpow_neg_one, intValue?_eq_some_iff, assignmentWithSubstitutedIntegralValuesWithPowers,
    assignmentWithIntegralValues, List.lookup] $[$loc]?)

/-- Take `a=c=d=e=1,b=-5,f=2,x=0`. All source radicals are one; the written
residual has radicand `-1` at the defined substituted point `1`. -/
theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted) rfl (sample (-5) 2) 0 ?_ ?_
    (rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted).integrals.head! (by simp [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, List.head!]) ?_ (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads]))
  · quotient_values [E]
  · filter_upwards [source_near_zero (-5) 2] with z hz
    have hb : 0 < 1 + -(5 * z ^ 2) := by linarith [hz.2.2]
    have hb' : 5 * z^2 ≤ 1 := by linarith
    quotient_values [E, hz.1.le, hz.2.1.le, hb', (Real.sqrt_pos.2 hb).ne', (Real.sqrt_pos.2 hz.1).ne',
      (Real.sqrt_pos.2 hz.2.1).ne', (Real.sqrt_pos.2 hz.2.2).ne']
  · quotient_values [E, Real.sqrt_one]

/-- The determinant is a separate obstruction. For all coefficients one,
the coordinate is constant and the printed prefactor divides by zero. -/
theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_not_holds_real_at_coincidence :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  obtain ⟨Φ, hΦ⟩ := exists_substitution_result_defined_at_one rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted
    (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted.heads])) (by intro i hi; simp [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution] at hi; rcases hi with rfl; rfl)
    (sample 1 1) (by quotient_values [E]) (by
      intro z hz _
      have hL : 0 < 1+z := by linarith
      have hQ : 0 < 1+z^2 := by positivity
      quotient_values [E, hL.ne', hL.le, hQ.le, (Real.sqrt_pos.2 hL).ne', (Real.sqrt_pos.2 hQ).ne'])
  quotient_values [E] at hΦ

def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic : CalculusRule :=
  { rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted with
    id := (rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution).id ++ "WithUnnormalizedQuartic"
    conditions := nz delta :: written
    result := mul factor (v "I1")
    integrals := [("I1", mul (.int 1) (inv (root poly)))]
    description := "Square-root quotient substitution with the unnormalized residual quartic" }


set_option linter.unusedSimpArgs false in
def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, nz, delta, factor, poly, linear, quadratic, constantCoeff, middleCoeff, leadingCoeff, written,
    x, a, b, c, d, e, f, v] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at hc hF ⊢
  have n1 := hc
  have hP := (InterpretationLawsNearPoint.realWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.1) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hQ := (InterpretationLawsNearPoint.realWithHeads E).eventually_linear_radicand_ne_zero (hF.mono fun v h => h.1.1.2) (by by_contra z; push Not at z; exact n1 (by rw [z.1, z.2]; ring))
  have hX : ∀ᶠ v in 𝓝 t, HasStrictDerivAt (fun v => (a + b * v ^ 2)) (b * (2 * v)) v ∧ (FieldInterpretation.real.withHeadInterpretation E).rootDefined (a + b * v ^ 2) 2 ∧ (a + b * v ^ 2) ≠ 0 := hF.mono fun v h => by
    refine ⟨?_, h.1.2, fun z => ?_⟩
    · exact (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
    · have k := h.2
      have k1 := L.root_sq _ h.1.2
      rw [z] at k k1
      exact k (by rw [pow_eq_zero_iff two_ne_zero |>.1 k1, mul_zero])
  have q : ∀ᶠ v in 𝓝 t, (FieldInterpretation.real.withHeadInterpretation E).rootDefined ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹) 2 ∧ (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹ ≠ 0 := by
    filter_upwards [hX, hP] with v h1 h2
    have h3 := pos_of_rootDefined_real_of_ne_zero h1.2.1 h1.2.2
    have h4 := h2.2.2
    have h5 : 0 < (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹ := mul_pos (mul_pos (by positivity) h3) (inv_pos.2 (by positivity))
    exact ⟨⟨by simp [intValue?_eq_some_iff], h5.le⟩, h5.ne'⟩
  have sP := L.eventually_hasStrictDerivAt_root_comp hP
  have sQ := L.eventually_hasStrictDerivAt_root_comp hQ
  have sX := L.eventually_hasStrictDerivAt_root_comp hX
  have cq := L.continuousAt_root_comp (u := fun v => (d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹) ((continuousAt_const.mul hX.self_of_nhds.1.hasDerivAt.continuousAt).mul ((hP.self_of_nhds.1.hasDerivAt.continuousAt.pow 2).inv₀ (pow_ne_zero 2 hP.self_of_nhds.2.2))) q.self_of_nhds
  replace q := q.mono fun v h => L.root_sq_eq_and_root_ne_zero h
  have hκ := eventually_const_of_sq (κ := fun v => -2 * (c + d * v) * (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2)⁻¹) (t := t)
      (K := 4) (((continuousAt_const.mul hP.self_of_nhds.1.hasDerivAt.continuousAt).mul cq).mul ((continuousAt_const.mul sX.self_of_nhds.2.2.hasDerivAt.continuousAt).inv₀ (mul_ne_zero n1 sX.self_of_nhds.1)))
      (by norm_num) (by
    filter_upwards [hP, hX, sX, q] with v hP hX sX q
    obtain ⟨-, -, P0⟩ := hP
    obtain ⟨-, -, X0⟩ := hX
    simp only [mul_pow, inv_pow, sX.2.1, q.2.2.1]
    generalize (c + d * v) = P at P0 ⊢
    generalize (a + b * v ^ 2) = X at X0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    field_simp
    norm_num)

  refine ⟨-2 * (c + d * t) * (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * t ^ 2) * ((c + d * t) ^ 2)⁻¹) 2 * ((d * e + -1 * c * f) * (FieldInterpretation.real.withHeadInterpretation E).root (a + b * t ^ 2) 2)⁻¹, fun v => (f * (c + d * v) - (e + f * v) * d) * (2 * (c + d * v) * (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 * (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2)⁻¹, ?_⟩
  filter_upwards [hF, hP, hQ, hX, sP, sQ, sX, q, hκ] with v hv hP hQ hX sP sQ sX q hκ
  have y2 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 2 = (e + f * v) * (c + d * v)⁻¹ := by
    rw [mul_pow, inv_pow, sP.2.1, sQ.2.1]
  have y4 : ((FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 * ((FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2)⁻¹) ^ 4 = ((e + f * v) * (c + d * v)⁻¹) ^ 2 := by
    rw [← y2]; ring
  obtain ⟨-, rP, P0⟩ := hP
  obtain ⟨-, rQ, Q0⟩ := hQ
  obtain ⟨-, rX, X0⟩ := hX
  have dy := hasStrictDerivAt_root_div_root (rN := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2) (rD := fun v => (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2) sQ sP
  obtain ⟨p0, p2, -⟩ := sP
  obtain ⟨q0, q2, -⟩ := sQ
  obtain ⟨x0, x2, -⟩ := sX
  obtain ⟨d1, -, z1, r1⟩ := q
  have dk : f * (c + d * v) - (e + f * v) * d = -1 * (d * e + -1 * c * f) := by ring
  have t1 : (b * e ^ 2 + a * f ^ 2) +
      -1 * (2 * b * c * e + 2 * a * d * f) * ((e + f * v) * (c + d * v)⁻¹) +
      (b * c ^ 2 + a * d ^ 2) * ((e + f * v) * (c + d * v)⁻¹)^2 =
      (d * e + -1 * c * f)^2 * (a + b * v^2) * ((c + d * v)^2)⁻¹ := by
    field_simp [P0]
    ring

  simp only [y2, y4, t1]
  rw [dk] at dy ⊢
  refine ⟨⟨?_, dy, ?_⟩, ⟨?_, hκ⟩, ?_, ?_⟩
  · simp only [rP, rQ, p0, not_false_eq_true, and_self]
  · exact mul_ne_zero (mul_ne_zero (by norm_num) n1) (inv_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero P0) p0) q0))
  · simp only [n1, P0, rX, x0, d1, mul_eq_zero, pow_eq_zero_iff two_ne_zero, or_false, not_false_eq_true, and_self]
  · simp only [d1, r1, not_false_eq_true, and_self]
  · rw [← hκ]
    generalize (FieldInterpretation.real.withHeadInterpretation E).root ((d * e + -1 * c * f) ^ 2 * (a + b * v ^ 2) * ((c + d * v) ^ 2)⁻¹) 2 = R1 at r1 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (c + d * v) 2 = RP at p0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (e + f * v) 2 = RQ at q0 ⊢
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (a + b * v ^ 2) 2 = RX at x0 ⊢
    generalize (d * e + -1 * c * f) = δ at n1 ⊢
    generalize (c + d * v) = P at P0 ⊢
    field_simp

/-- At coincidence, collapse the two square roots of the affine factors.
This is a reduction in the original variable; it does not pretend the
constant quotient is an integration coordinate. -/
def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots : CalculusRule :=
  { rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted with
    id := (rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution).id ++ "WithCoincidentRoots"
    shape := .antiderivRec
    substs := []
    conditions := .eq delta (.int 0) :: written
    result := mul (inv (root ratio)) (v "I1")
    integrals := [("I1", inv (mul linear (root quadratic)))]
    description := "Collapse proportional affine square roots without changing coordinate" }


def rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots.heads rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitution, delta, ratio, ratioDen, written, nz, quadratic, linear, x, a, b, c, d, e, f,
    v] at hc ht ⊢
  read_rule at hc ht ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d,
    env "e" = e, env "f" = f at hc ht ⊢
  have hδ := hc
  obtain ⟨⟨⟨hP, hR⟩, hQ⟩, hPRQ⟩ := ht
  have rP0 := left_ne_zero_of_mul (left_ne_zero_of_mul hPRQ)
  have rR0 := right_ne_zero_of_mul (left_ne_zero_of_mul hPRQ)
  have rQ0 := right_ne_zero_of_mul hPRQ
  obtain ⟨_, P0⟩ := L.radicand_ne_zero_of_root_ne_zero ⟨hP, rP0⟩
  obtain ⟨_, R0⟩ := L.radicand_ne_zero_of_root_ne_zero ⟨hR, rR0⟩
  have Ppos := pos_of_rootDefined_real_of_ne_zero hP P0
  have Rpos := pos_of_rootDefined_real_of_ne_zero hR R0
  have hden : c^2+d^2 ≠ 0 := by
    intro he
    have hc : c = 0 := by nlinarith [sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c]
    exact P0 (by simp [hc, hd])
  let k := (c*e+d*f)*(c^2+d^2)⁻¹
  have hm : e+f*t = k*(c+d*t) := by
    dsimp only [k]
    field_simp
    linear_combination (d-c*t) * hδ
  have hfun : 0 < k := by
    have he : k = (e+f*t)/(c+d*t) := (eq_div_iff P0).2 hm.symm
    rw [he]
    exact div_pos Rpos Ppos
  have rv (z : ℝ) : (FieldInterpretation.real.withHeadInterpretation E).root z 2 = √z := rfl
  have hRprod : √(e+f*t) = √(k)*√(c+d*t) := by
    rw [hm, Real.sqrt_mul hfun.le]
  have hroot := (Real.sqrt_pos.2 hfun).ne'
  have hrootd : (FieldInterpretation.real.withHeadInterpretation E).rootDefined (k) 2 :=
    (real_rootDefined_iff _).2 hfun.le
  refine ⟨fun _ => 0, fun _ => (√(k))⁻¹, 0, fun _ _ => by simp [rv, k],
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · exact ⟨hQ, mul_ne_zero P0 rQ0⟩
  · exact ⟨⟨hden, hrootd⟩, by simpa only [rv] using hroot⟩
  · simp only [rv, one_mul, zero_add, hRprod]
    have hcircle : √(c+d*t) * (√(k)*√(c+d*t)) = (c+d*t)*√(k) := by
      calc
        √(c+d*t) * (√(k)*√(c+d*t)) = (√(c+d*t))^2 * √(k) := by ring
        _ = _ := by rw [Real.sq_sqrt Ppos.le]
    rw [hcircle]
    simp [mul_inv_rev, mul_comm, mul_left_comm, mul_assoc]

/-- The nonzero and zero determinant charts cover the unrestricted written source. -/
theorem rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionAsPrinted [] [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic, rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, sample (-5) 2, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    quotient_values [E]
  · simp only [CoverageReading.real]
    filter_upwards [source_near_zero (-5) 2] with z hz
    have hb : 0 < 1 + -(5 * z ^ 2) := by linarith [hz.2.2]
    have hb' : 5 * z^2 ≤ 1 := by linarith
    quotient_values [E, hz.1.le, hz.2.1.le, hb', (Real.sqrt_pos.2 hb).ne',
      (Real.sqrt_pos.2 hz.1).ne', (Real.sqrt_pos.2 hz.2.1).ne']
  · intro E _ env t h
    by_cases hδ : (CoverageReading.real E).condition env (nz delta)
    · exact ⟨rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic, by simp,
      by simpa [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithUnnormalizedQuartic, written] using hδ, h.2⟩
    · have he : (CoverageReading.real E).condition env (.eq delta (.int 0)) := by
        simp only [CoverageReading.real] at hδ ⊢
        read_rule at hδ ⊢
        exact not_not.mp hδ
      exact ⟨rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots, by simp,
      by simpa [rubi01_01_02_09Rule102OneOverProductOfTwoSqrtsOfLinearAndSqrtQuadraticBinomialSubstitutionWithCoincidentRoots, written] using he, h.2⟩

end OSR.Rubi

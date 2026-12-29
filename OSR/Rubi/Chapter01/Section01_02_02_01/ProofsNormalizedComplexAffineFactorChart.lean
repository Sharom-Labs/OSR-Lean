module

public import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules010To022
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules003To011WithFunctionFactor
public import OSR.Toolkit.GroupedTrinomialPower
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.OppositeArguments
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.WithoutHeads

@[expose] public section
noncomputable section

/-! # Complex affine factors with a source-imposed first cut

A nonintegral `q` forces the first factor off the cut; on the real line the
product then forces the second factor to be positive. Away from the real line
the two factors have opposite imaginary parts.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem split_linear_factors {a b c d e X p q : ℂ} (hd : d ≠ 0) (he : e ≠ 0)
    (h : c * d ^ 2 + -1 * b * d * e + a * e ^ 2 = 0)
    (hs : (∃ k : ℤ, p = k) ∨ ∃ a' c' d' e' : ℝ, 0 < a' ∧ c' < 0 ∧ (0 < d' ∨ ¬ ∃ k : ℤ, q = k) ∧
      a = a' ∧ c = c' ∧ d = d' ∧ e = e')
    (hU : d + e * X ∈ Complex.slitPlane ∨ d + e * X ≠ 0 ∧ ∃ k : ℤ, q = k)
    (hQ : a + b * X + c * X ^ 2 ∈ Complex.slitPlane ∨
      a + b * X + c * X ^ 2 ≠ 0 ∧ ∃ k : ℤ, p = k) :
    (d + e * X ∈ Complex.slitPlane ∨ d + e * X ≠ 0 ∧ ∃ k : ℤ, p + q = k) ∧
      (a * d⁻¹ + c * e⁻¹ * X ∈ Complex.slitPlane ∨ a * d⁻¹ + c * e⁻¹ * X ≠ 0 ∧ ∃ k : ℤ, p = k) ∧
      (d + e * X) ^ (p + q) * (a * d⁻¹ + c * e⁻¹ * X) ^ p =
        (d + e * X) ^ q * (a + b * X + c * X ^ 2) ^ p := by
  have eQ : a + b * X + c * X ^ 2 = (d + e * X) * (a * d⁻¹ + c * e⁻¹ * X) := by
    field_simp
    linear_combination -X * h
  have hQ0 : a + b * X + c * X ^ 2 ≠ 0 := hQ.elim Complex.slitPlane_ne_zero And.left
  rw [eQ] at hQ hQ0
  have hU0 := left_ne_zero_of_mul hQ0
  have hW0 := right_ne_zero_of_mul hQ0
  rw [eQ, Complex.cpow_add _ _ hU0]
  by_cases hp : ∃ k : ℤ, p = k
  · obtain ⟨k, rfl⟩ := hp
    refine ⟨hU.imp_right fun ⟨h, j, hj⟩ => ⟨h, k + j, by rw [hj]; push_cast; ring⟩,
      .inr ⟨hW0, k, rfl⟩, ?_⟩
    simp only [Complex.cpow_intCast, mul_zpow]
    ring
  obtain ⟨a', c', d', e', ha, hc, hd', rfl, rfl, rfl, rfl⟩ := hs.resolve_left hp
  have he' : e' ≠ 0 := by exact_mod_cast he
  have hr : c' * (e' ^ 2)⁻¹ < 0 := mul_neg_of_neg_of_pos hc (inv_pos.2 (by positivity))
  have eW : (a' : ℂ) * (d' : ℂ)⁻¹ + c' * (e' : ℂ)⁻¹ * X =
      ((a' * d'⁻¹ - c' * (e' ^ 2)⁻¹ * d' : ℝ) : ℂ) + ((c' * (e' ^ 2)⁻¹ : ℝ) : ℂ) * (d' + e' * X) := by
    push_cast
    field_simp
    ring
  rw [eW] at hQ hW0 ⊢
  generalize hs : a' * d'⁻¹ - c' * (e' ^ 2)⁻¹ * d' = s at *
  generalize c' * (e' ^ 2)⁻¹ = r at *
  generalize (d' : ℂ) + e' * X = U at *
  have him : ((s : ℂ) + (r : ℂ) * U).im = r * U.im := by simp
  have hre : ((s : ℂ) + (r : ℂ) * U).re = s + r * U.re := by simp
  have hQs := hQ.resolve_right fun h => hp h.2
  have hUs : U ∈ Complex.slitPlane := by
    rcases hd' with hd' | hq
    · have hs0 : 0 < s := by
        have := mul_pos ha (inv_pos.2 hd')
        have := mul_neg_of_neg_of_pos hr hd'
        rw [← hs]
        linarith
      by_contra hn
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hn
      have h1 : U = ((U.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hn.2])
      rw [h1] at hQs
      have h2 : 0 < s + r * U.re := by nlinarith [mul_nonneg_of_nonpos_of_nonpos hr.le hn.1]
      have h3 : ((U.re : ℝ) : ℂ) * ((s : ℂ) + r * ((U.re : ℝ) : ℂ)) =
          ((U.re * (s + r * U.re) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, Complex.ofReal_mem_slitPlane] at hQs
      nlinarith
    · exact hU.resolve_right fun h => hq h.2
  have hW : (s : ℂ) + r * U ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff, him, hre]
    by_cases hi : U.im = 0
    · left
      have h1 : U = ((U.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
      have h2 : 0 < U.re := by
        rw [h1, Complex.ofReal_mem_slitPlane] at hUs
        exact hUs
      rw [h1] at hQs
      have h3 : ((U.re : ℝ) : ℂ) * ((s : ℂ) + r * ((U.re : ℝ) : ℂ)) =
          ((U.re * (s + r * U.re) : ℝ) : ℂ) := by push_cast; ring
      rw [h3, Complex.ofReal_mem_slitPlane] at hQs
      exact (pos_iff_pos_of_mul_pos hQs).1 h2
    · exact .inr (mul_ne_zero hr.ne hi)
  refine ⟨.inl hUs, .inl hW, ?_⟩
  rw [mul_cpow_of_im_opposite_signs p hUs hW]
  · ring
  rw [him]
  rcases le_total 0 U.im with hi | hi
  · exact .inl ⟨hi, mul_nonpos_of_nonpos_of_nonneg hr.le hi⟩
  · exact .inr ⟨hi, mul_nonneg_of_nonpos_of_nonpos hr.le hi⟩

abbrev Section01_02_02_01.firstFactorConditions : List Condition :=
  let cs := rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerate.conditions
  cs.take 3 ++
    [.or (.int (.var "p")) (.or (.gt (.var "d") (.int 0)) (.nint (.var "q"))),
      .or (.int (.var "p")) (.or (.gt (.var "d") (.int 0)) (.gt (.int 0) (.var "d")))] ++ cs.drop 4

/-- For negative real `d`, retain the literal first cut via nonintegral `q`. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor : CalculusRule :=
  { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerate with
    id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
    conditions := Section01_02_02_01.firstFactorConditions }

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor_holds_off_all_cuts : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor.HoldsOffAllCuts .complex := by
  refine InterpretationLaws.complex.reduction_holds (derivative% rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor) rfl (by decide)
    fun env hc x hF => ?_
  simp only [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor, Section01_02_02_01.firstFactorConditions, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerate, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,     AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n,
    env "n2" = n2, env "p" = p, env "q" = q, env "u" = u at *
  obtain ⟨rfl, h, ha, hq, hd, hc', he2, hd0, he0⟩ := hc
  have re : ∀ z : ℂ, z.im = 0 → z = ((z.re : ℝ) : ℂ) := fun z h =>
    Complex.ext (by simp) (by simp [h])
  have hs : (∃ k : ℤ, p = k) ∨ ∃ a' c' d' e' : ℝ, 0 < a' ∧ c' < 0 ∧ (0 < d' ∨ ¬ ∃ k : ℤ, q = k) ∧
      a = a' ∧ c = c' ∧ d = d' ∧ e = e' := by
    by_cases hp : ∃ k : ℤ, p = k
    · exact .inl hp
    obtain ⟨-, a1, a2⟩ := ha.resolve_left hp
    obtain ⟨c1, -, c2⟩ := hc'.resolve_left hp
    obtain ⟨-, e1, e2⟩ := he2.resolve_left hp
    have e3 : e.im = 0 := by
      simp only [pow_two, Complex.mul_im, Complex.mul_re, Complex.zero_re] at e1 e2
      have h1 : e.re * e.im = 0 := by linarith
      rcases mul_eq_zero.1 h1 with h2 | h2
      · rw [h2] at e2
        nlinarith [mul_self_nonneg e.im]
      · exact h2
    have ⟨d1, d2⟩ : d.im = 0 ∧ (0 < d.re ∨ ¬ ∃ k : ℤ, q = k) := by
      rcases hq.resolve_left hp with hg | hq
      · exact ⟨hg.2.1, .inl hg.2.2⟩
      · refine ⟨?_, .inr hq⟩
        rcases hd.resolve_left hp with hd | hd
        · exact hd.2.1
        · exact hd.1
    exact .inr ⟨a.re, c.re, d.re, e.re, a2, c2, d2, re a a1, re c c1, re d d1, re e e3⟩
  obtain ⟨⟨hx, hU⟩, -, hQ⟩ := hF
  have e2 : PowerExtension.complex.pow x (2 * n) = PowerExtension.complex.pow x n ^ 2 := by
    change x ^ (2 * n) = (x ^ n) ^ 2
    rw [← Complex.cpow_nat_mul]
    norm_num
  rw [e2] at hQ ⊢
  obtain ⟨k1, k2, k3⟩ := split_linear_factors hd0 he0 h hs hU hQ
  refine ⟨⟨⟨hx, k1⟩, ⟨hd0, he0, hx⟩, k2⟩, ?_⟩
  change u * (d + e * PowerExtension.complex.pow x n) ^ (p + q) *
    (a * d⁻¹ + c * e⁻¹ * PowerExtension.complex.pow x n) ^ p = u * (d + e * PowerExtension.complex.pow x n) ^ q *
    (a + b * PowerExtension.complex.pow x n + c * PowerExtension.complex.pow x n ^ 2) ^ p
  linear_combination u * k3

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor_holds_complex : rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor_holds_off_all_cuts

/-- The same chart with an arbitrary written factor `u(x)`. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor : CalculusRule :=
  { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor with
    id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
    conditions := Section01_02_02_01.firstFactorConditions }

noncomputable def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor_holds_complex :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor.HoldsForAllExponentsWithHeads
      rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_complex_of_constant_factor (u := "u") (by decide) {}
    (holdsOffAllCutsWithHeads_complex_of_holds_f (by decide) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor_holds_off_all_cuts)

abbrev Section01_02_02_01.exampleParameters (s : String) : ℂ :=
  if s = "b" then 0 else if s = "c" ∨ s = "d" then -1 else
  if s = "n2" then 2 else if s = "p" ∨ s = "q" then 1 / 2 else 1

/-- At `x = i`, the factors are `−1 ± i`, with positive product `2`, although `d < 0`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor_instance_complex :
    ∃ env x, env "d" = -1 ∧
      (∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c) ∧
      DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" x) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor.body := by
  refine ⟨Section01_02_02_01.exampleParameters, Complex.I, rfl, ?_⟩
  norm_num [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactor, Section01_02_02_01.firstFactorConditions, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerate, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting,
    ConditionHoldsWithPowers, Section01_02_02_01.exampleParameters, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Function.update, intValue?_eq_some_iff, Complex.cpow_two, Complex.I_sq]
  exact .inr (one_half_ne_int (𝕜 := ℂ))

/-- The same negative-scale instance with `u(x) = 1`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor.conditions, ConditionHoldsWithPowers I P Section01_02_02_01.exampleParameters c) ∧
      DefinedWithPowers I P (Function.update Section01_02_02_01.exampleParameters "x" Complex.I) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor.body := by
  norm_num [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithDefinedFirstFactorFunctionFactor, Section01_02_02_01.firstFactorConditions, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerateFunctionFactor, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingRealConstantsNondegenerate,
    ConditionHoldsWithPowers, Section01_02_02_01.exampleParameters, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff,
    Function.update, intValue?_eq_some_iff, Complex.cpow_two, Complex.I_sq]
  exact .inr (one_half_ne_int (𝕜 := ℂ))


abbrev groupedQuarticCoordinate : Expr := .pow (.var "x") (.var "n")
abbrev groupedQuarticWeight (W : Expr) : Expr :=
  .app2 .mul W (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") groupedQuarticCoordinate)) (.var "q"))

abbrev groupedQuarticConditions : List Condition :=
  .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")) :: affineRootConditions

private theorem grouped_quartic_reduction (E : HeadInterpretation ℂ) (W : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" groupedQuarticConditions
      (groupedTrinomialSource (groupedQuarticWeight W) groupedQuarticCoordinate (.pow (.var "x") (.var "n2")))
      (.var "I1") [("I1", groupedTrinomialResidual (groupedQuarticWeight W) groupedQuarticCoordinate)] :=
  grouped_trinomial_reduction E groupedQuarticConditions _ _ _
    (fun _ h => List.mem_cons_of_mem _ h) fun env hc x => grouped_monomial_square E env x (hc _ List.mem_cons_self)

/-- Factor the trinomial in the written coordinate without changing the sheet of its power. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  offCutComplex := []
  integrals := [("I1", groupedTrinomialResidual (groupedQuarticWeight (.var "u")) groupedQuarticCoordinate)]
  conditions := groupedQuarticConditions }

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower_holds_complex :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact grouped_quartic_reduction E (.var "u")

/-- Factor the trinomial in the written coordinate without changing the sheet of its power. -/
def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor : CalculusRule := { rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor with
  id := "integration.rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.1 (a+b x^2+c x^4)^p.m:10"
  offCutComplex := []
  integrals := [("I1", groupedTrinomialResidual (groupedQuarticWeight (.fn "u" (.args [(.var "x")]))) groupedQuarticCoordinate)]
  conditions := groupedQuarticConditions }

def rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor_holds_complex :
    rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.heads .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine ⟨by simp [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  exact grouped_quartic_reduction E (.fn "u" (.args [(.var "x")]))


def groupedNormalizedComplexAffineFactorChartExample : String → ℂ
  | "b" => 1
  | "c" => 1
  | "e" => Complex.I
  | "p" => 1 / 2
  | "n" => 1
  | "n2" => 2
  | "q" => 1
  | "u" => 1
  | _ => 0

/-- On the regular source at `x = 1`, the nonreal slope is allowed even when `d = 0`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.conditions, ConditionHoldsWithPowers I P groupedNormalizedComplexAffineFactorChartExample c) ∧
      DefinedWithPowers I P (Function.update groupedNormalizedComplexAffineFactorChartExample "x" 1) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower.body := by
  norm_num [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPower, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewriting, groupedQuarticConditions,
    affineRootConditions, ConditionHoldsWithPowers, groupedNormalizedComplexAffineFactorChartExample, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Function.update, Expr.closed,
    Complex.cpow_two, Complex.I_sq]

/-- On the regular source at `x = 1`, the nonreal slope is allowed even when `d = 0`. -/
theorem rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.conditions, ConditionHoldsWithPowers I P groupedNormalizedComplexAffineFactorChartExample c) ∧
      DefinedWithPowers I P (Function.update groupedNormalizedComplexAffineFactorChartExample "x" 1) rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor.body := by
  norm_num [rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingWithGroupedTrinomialPowerFunctionFactor, rubi01_02_02_01Rule010FunctionTimesBinomialPowerTimesTrinomialPowerRewritingFunctionFactor, groupedQuarticConditions,
    affineRootConditions, ConditionHoldsWithPowers, groupedNormalizedComplexAffineFactorChartExample, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff, Function.update, Expr.closed,
    Complex.cpow_two, Complex.I_sq]

end OSR.Rubi

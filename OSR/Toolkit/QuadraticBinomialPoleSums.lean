module

public import OSR.Toolkit.PartialFractions
public import OSR.Toolkit.QuadraticFractionExpansion

@[expose] public section

/-! # Negative integer powers of a quadratic binomial with distinct roots -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul

/-- The root of `-a/b`, interpreted by the same constant-root convention as quadratic fractions. -/
def quadraticBinomialPoleRoot : Expr :=
  quadraticFractionCoefficientRoot (.app2 .div (.app1 .neg (.var "a")) (.var "b"))

/-- Expand `(a + b x²)^p` as powers of `x − r` and `x + r`, with `r² = -a/b`. -/
def quadraticBinomialPoleSums : Expr :=
  let r := quadraticBinomialPoleRoot
  let x := Expr.var "x"
  let A := x +ₑ .app1 .neg r
  let B := x +ₑ r
  let D := .int 2 *ₑ r
  let scale := Expr.pow (.var "b") (.var "p")
  scale *ₑ Expr.partialFractionTerms A (.int (-1)) (.int 1) D "p" "p" +ₑ
    scale *ₑ Expr.partialFractionTerms B (.int 1) (.int (-1)) D "p" "p"

/-- Read the expansion where the original quadratic power is defined. -/
theorem quadratic_binomial_pole_sums_read {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} {ρ : String → K}
    (L : PowerDerivativeLaws I P) (R : QuadraticFractionRootLaw I)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) {M : ℕ}
    (hp : ρ "p" = ((-(M + 1 : ℕ) : ℤ) : K)) (hn : ρ "n" = 2) (hb : ρ "b" ≠ 0)
    (hr : DefinedWithPowers I P ρ quadraticBinomialPoleRoot)
    (hr0 : evalWithPowers I P ρ quadraticBinomialPoleRoot ≠ 0)
    (hd : DefinedWithPowers I P ρ (.pow (.var "a" +ₑ .var "b" *ₑ .pow (.var "x") (.var "n")) (.var "p"))) :
    DefinedWithPowers I P ρ quadraticBinomialPoleSums ∧
      evalWithPowers I P ρ quadraticBinomialPoleSums =
        evalWithPowers I P ρ (.pow (.var "a" +ₑ .var "b" *ₑ .pow (.var "x") (.var "n")) (.var "p")) := by
  let r := evalWithPowers I P ρ quadraticBinomialPoleRoot
  have hs : r ^ 2 = -(ρ "a") / ρ "b" := by
    simpa [r, quadraticBinomialPoleRoot, quadraticFractionCoefficientRoot, evalWithPowers] using R.sq _ hr.1.2
  have h := pow_negative_read L hp hd
  have hx2 : P.pow (ρ "x") (ρ "n") = ρ "x" ^ 2 := by rw [hn]; exact L.pow_two _
  have hf : ρ "b" * ((ρ "x" + -r) * (ρ "x" + r)) = ρ "a" + ρ "b" * ρ "x" ^ 2 := by
    have he : ρ "b" * r ^ 2 = -(ρ "a") := by rw [hs, mul_div_cancel₀ _ hb]
    linear_combination -he
  have hf0 : ρ "b" * ((ρ "x" + -r) * (ρ "x" + r)) ≠ 0 := by
    rw [hf]; simpa [evalWithPowers, hx2] using h.1
  have hA := left_ne_zero_of_mul (right_ne_zero_of_mul hf0)
  have hC := right_ne_zero_of_mul (right_ne_zero_of_mul hf0)
  have hD : 2 * r ≠ 0 := mul_ne_zero two_ne_zero hr0
  have d : ∀ e ∈ [(.var "x" +ₑ .app1 .neg quadraticBinomialPoleRoot),
      (.var "x" +ₑ quadraticBinomialPoleRoot), .int (-1), .int 1, .int 2 *ₑ quadraticBinomialPoleRoot],
      DefinedWithPowers I P ρ e := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨trivial, hr⟩, ⟨trivial, hr⟩, trivial, trivial, ⟨trivial, hr⟩⟩
  have hP := partial_fractions_read L hB hS (by decide : "p" ≠ "k") (by decide : "p" ≠ "k")
    (by decide) hp hp d hA hC (by simpa [evalWithPowers] using hD)
    (by simp only [evalWithPowers, Int.cast_ofNat, Int.cast_neg, Int.cast_one]; change 1 * (ρ "x" + r) + -1 * (ρ "x" + -r) = 2 * r; ring)
  have hb' : DefinedWithPowers I P ρ (.pow (.var "b") (.var "p")) :=
    ⟨trivial, trivial, .inr (by change P.powDefined (ρ "b") (ρ "p"); rw [hp]; exact L.int_defined _ _ hb)⟩
  refine ⟨⟨⟨hb', hP.1.1⟩, hb', hP.1.2⟩, ?_⟩
  rw [h.2]
  dsimp only [quadraticBinomialPoleSums, evalWithPowers]
  rw [← mul_add]
  change P.pow (ρ "b") (ρ "p") * evalWithPowers I P ρ (.partialFractions _ _ _ _ _ "p" "p") = _
  rw [hP.2]
  change P.pow (ρ "b") (ρ "p") * (((ρ "x" + -r) ^ (M + 1))⁻¹ * ((ρ "x" + r) ^ (M + 1))⁻¹) =
    ((ρ "a" + ρ "b" * P.pow (ρ "x") (ρ "n")) ^ (M + 1))⁻¹
  rw [hx2, ← hf, hp, L.pow_int, zpow_neg, zpow_natCast, mul_pow, mul_pow, mul_inv, mul_inv]

/-- The quadratic branch of the negative-power expansion. A nonzero, defined root also excludes `b = 0`. -/
def quadraticBinomialPoleConditions : List Condition :=
  [.int (.var "p"), .gt (.int 0) (.var "p"), .eq (.var "n") (.int 2),
    .ne quadraticBinomialPoleRoot (.int 0)]

/-- The integrand factor to replace, leaving all other factors unchanged. -/
def quadraticBinomialPower : Expr :=
  .pow (.var "a" +ₑ .var "b" *ₑ .pow (.var "x") (.var "n")) (.var "p")

structure IsQuadraticBinomialPoleSums (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", newIntegrand r)] := by rfl
  expansion : (newIntegrand r).expandedFactor = quadraticBinomialPoleSums := by rfl
  factors : @List.isPerm _ instBEqOfDecidableEq r.body.factors
    ((newIntegrand r).cofactors.flatMap Expr.factors ++ quadraticBinomialPower.factors) = true := by decide
  conditions : r.conditions = quadraticBinomialPoleConditions := by rfl
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

private theorem holds_away_from_excluded_points_of_quadratic_binomial_poles
    {K : Type} [NontriviallyNormedField K] [CharZero K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : PolynomialLawsNearPoint I P) (R : QuadraticFractionRootLaw I)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) {r : CalculusRule}
    (h : IsQuadraticBinomialPoleSums r) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, h.excluded,
    CalculusRule.HoldsForIntegrandWithPowers, h.shape, h.x, h.result, h.integrals, h.conditions]
  refine reductionHoldsForAllExponents_expand_factor (by decide) (e := quadraticBinomialPower)
    ((@List.isPerm_iff _ instBEqOfDecidableEq _ _ _).1 h.factors) fun env hc t hd => ?_
  obtain ⟨M, hM⟩ := exists_nat_of_negative_integer_exponent L hc (by decide :
    negativeIntegerExponent quadraticBinomialPoleConditions "p" = true)
  have hn := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have hn' : env "n" = 2 := by simpa [ConditionHoldsWithPowers, evalWithPowers] using hn.2.2
  have repr : ∀ ρ : String → K, DefinedWithPowers I P ρ quadraticBinomialPoleRoot ↔
      ρ "b" ≠ 0 ∧ I.lnDefined (-(ρ "a") / ρ "b") := by
    intro ρ
    simp [quadraticBinomialPoleRoot, quadraticFractionCoefficientRoot, DefinedWithPowers, evalWithPowers]
  have hb := (repr env).1 hr.1
  let ρ := Function.update env "x" t
  have hr' : DefinedWithPowers I P ρ quadraticBinomialPoleRoot := (repr ρ).2 (by
    simpa [ρ, Function.update_of_ne] using hb)
  have hr0 : evalWithPowers I P ρ quadraticBinomialPoleRoot ≠ 0 := by
    simpa [ρ, quadraticBinomialPoleRoot, quadraticFractionCoefficientRoot, evalWithPowers, Function.update_of_ne] using hr.2.2
  rw [h.expansion]
  exact quadratic_binomial_pole_sums_read L.pow R hB hS (ρ := ρ)
    (by simpa [ρ, Function.update_of_ne] using hM) (by simpa [ρ, Function.update_of_ne] using hn')
    (by simpa [ρ, Function.update_of_ne] using hb.1) hr' hr0 hd

/-- Real partial fractions for the distinct-real-roots branch. -/
theorem holds_for_all_exponents_real_of_quadratic_binomial_poles {r : CalculusRule} (h : IsQuadraticBinomialPoleSums r) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [h.offCutReal]
  exact holds_away_from_excluded_points_of_quadratic_binomial_poles (PolynomialLawsNearPoint.realWithHeads E)
    ⟨QuadraticFractionRootLaw.real.sq⟩ (hE binomial (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) h

/-- Complex partial fractions for the distinct-roots branch. -/
theorem holds_for_all_exponents_complex_of_quadratic_binomial_poles {r : CalculusRule} (h : IsQuadraticBinomialPoleSums r) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [h.offCutComplex]
  exact holds_away_from_excluded_points_of_quadratic_binomial_poles (PolynomialLawsNearPoint.complexWithHeads E)
    ⟨QuadraticFractionRootLaw.complex.sq⟩ (hE binomial (by simp) _ rfl) (hE finiteSum (by simp) _ rfl) h

end OSR.Toolkit

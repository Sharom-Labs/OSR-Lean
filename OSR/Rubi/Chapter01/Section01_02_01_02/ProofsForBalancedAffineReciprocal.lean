module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRule063AndVersion4_16Rules099To100
public import OSR.Toolkit.BalancedAffineReciprocal
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Two balanced quadratic powers with a resonant hypergeometric coefficient -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.BalancedAffineReciprocal
open OSR.FractionalPower.RealCounterexample Filter Topology

namespace BalancedAffineSelectors

abbrev resultant (full : Bool) := add
  (if full then add (mul (v "c") (squareExpr (v "d"))) (neg (mul (mul (v "b") (v "d")) (v "e")))
   else mul (v "c") (squareExpr (v "d"))) (mul (v "a") (squareExpr (v "e")))
abbrev discr := add (squareExpr (v "b")) (mul (mul (mul (z (-1)) (z 4)) (v "a")) (v "c"))
abbrev linearShift := add (mul (mul (z 2) (v "c")) (v "d")) (neg (mul (v "b") (v "e")))
abbrev tests (full : Bool) : List Condition := balance :: noninteger :: .ne (resultant full) (z 0) ::
  (if full then [.ne discr (z 0), .ne linearShift (z 0)] else [])

end BalancedAffineSelectors

open BalancedAffineSelectors

private def witness (s : String) : ℝ :=
  if s = "m" ∨ s = "c" then -1 else if s = "p" then -(1/2) else if s = "a" then 4 else 1

private theorem neg_half_ne_int (k : ℤ) : (-(1/2) : ℝ) ≠ k := by
  intro h
  have h' : ((2*k : ℤ) : ℝ) = -1 := by push_cast; linarith
  have h'' : (2*k : ℤ) = -1 := by exact_mod_cast h'
  omega

private theorem near_zero : ∀ᶠ x : ℝ in 𝓝 0,
    0 < 1+x ∧ 0 < 4+x+(-1)*x^2 ∧ 0 < 4+(-1)*x^2 := by
  have h₁ : Continuous (fun x : ℝ => 1+x) := by fun_prop
  have h₂ : Continuous (fun x : ℝ => 4+x+(-1)*x^2) := by fun_prop
  have h₃ : Continuous (fun x : ℝ => 4+(-1)*x^2) := by fun_prop
  filter_upwards [h₁.continuousAt.eventually_const_lt (by norm_num : (0:ℝ) < 1+0),
    h₂.continuousAt.eventually_const_lt (by norm_num : (0:ℝ) < 4+0+(-1)*0^2),
    h₃.continuousAt.eventually_const_lt (by norm_num : (0:ℝ) < 4+(-1)*0^2)] with x h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

local macro "read_balance_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, tests, balance, noninteger, resultant, discr, linearShift, witness, v, z, squareExpr, inv, mul, add,
    neg, neg_half_ne_int, intValue?_eq_some_iff, Expr.closed, Function.update, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, FieldInterpretation.real])

/-- The original result with no guards beyond the written selectors. -/
def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:99"
    conditions := tests true }

/-- The factor `m+1` vanishes at a regular source point. This is independent
of every interpretation of the hypergeometric head. -/
private theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted_refutes_closed_form_real (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ¬ rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.body := by
  dsimp only
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted) rfl witness 0 ?_ ?_ ?_
  · read_balance_witness [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted]
  · filter_upwards [near_zero] with x ⟨hL,hQ,hB⟩
    read_balance_witness [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm, hL, hL.ne', hQ, hQ.ne', hB, hB.ne']; linarith
  · read_balance_witness [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm]

noncomputable def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm.heads

/-- The zero factor `m+1` makes the printed result undefined, regardless of the Gauss head. -/
theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ h.1
  exact rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted_refutes_closed_form_real E (h.2 E hE)

/-- Reciprocal affine rewrite, valid without the discriminant or hypergeometric guards. -/
def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine : CalculusRule := movingRule rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm true

/-- Constant affine weight. -/
def rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine : CalculusRule := stationaryRule rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm true

theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine_holds_real : rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine.HoldsForAllExponents .real :=
  movingRule_holds_real rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm true rfl rfl

theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine_holds_real : rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine.HoldsForAllExponents .real :=
  stationaryRule_holds_real rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm true rfl rfl

/-- A source-only coverage certificate; neither alternative uses external heads. -/
theorem rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.heads [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.heads
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted.heads, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm.heads, Heads.hypergeometric2F1])
  refine ⟨by simp, ?_, ⟨E, witness, 0, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_balance_witness [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, CoverageReading.real]
  · filter_upwards [near_zero] with x ⟨hL,hQ,hB⟩
    read_balance_witness [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedForm, CoverageReading.real, hL, hL.ne', hQ, hQ.ne', hB, hB.ne']; linarith
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine, by simp, ?_, ht.2⟩
      intro cond hc
      simp only [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormWithStationaryAffine, stationaryRule, stationaryTests, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst cond
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine, by simp, ?_, ht.2⟩
      intro cond hc
      simp only [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormByReciprocalAffine, movingRule, movingTests, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ht.1 balance (by simp [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, tests])
      · exact ht.1 noninteger (by simp [rubi01_02_01_02Version4_16Rule099LinearPowerTimesQuadraticPowerClosedFormAsPrinted, tests])
      · exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩

/-- The original result with no guards beyond the written selectors. -/
def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm with
    id := rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:100"
    conditions := tests false }

/-- The factor `m+1` vanishes at a regular source point. This is independent
of every interpretation of the hypergeometric head. -/
private theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_refutes_closed_form_real (E : HeadInterpretation ℝ) :
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    ¬ rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.body := by
  dsimp only
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted) rfl witness 0 ?_ ?_ ?_
  · read_balance_witness [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted]
  · filter_upwards [near_zero] with x ⟨hL,hQ,hB⟩
    read_balance_witness [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm, hL, hL.ne', hQ, hQ.ne', hB, hB.ne']; linarith
  · read_balance_witness [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm]

noncomputable def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads : List HeadSemantics := rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm.heads

/-- The zero factor `m+1` makes the printed result undefined, regardless of the Gauss head. -/
theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_not_holds_real :
    ¬ rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real _ h.1
  exact rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_refutes_closed_form_real E (h.2 E hE)

/-- Reciprocal affine rewrite, valid without the discriminant or hypergeometric guards. -/
def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine : CalculusRule := movingRule rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm false

/-- Constant affine weight. -/
def rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine : CalculusRule := stationaryRule rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm false

theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine_holds_real : rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine.HoldsForAllExponents .real :=
  movingRule_holds_real rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm false rfl rfl

theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine_holds_real : rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine.HoldsForAllExponents .real :=
  stationaryRule_holds_real rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm false rfl rfl

/-- A source-only coverage certificate; neither alternative uses external heads. -/
theorem rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.real rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted.heads, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm.heads, Heads.hypergeometric2F1])
  refine ⟨by simp, ?_, ⟨E, witness, 0, hE, ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_balance_witness [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, CoverageReading.real]
  · filter_upwards [near_zero] with x ⟨hL,hQ,hB⟩
    read_balance_witness [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedForm, CoverageReading.real, hL, hL.ne', hQ, hQ.ne', hB, hB.ne']; linarith
  · intro E _ env t ht
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine, by simp, ?_, ht.2⟩
      intro cond hc
      simp only [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormWithStationaryAffine, stationaryRule, stationaryTests, List.mem_cons, List.not_mem_nil, or_false] at hc
      subst cond
      exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine, by simp, ?_, ht.2⟩
      intro cond hc
      simp only [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormByReciprocalAffine, movingRule, movingTests, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact ht.1 balance (by simp [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, tests])
      · exact ht.1 noninteger (by simp [rubi01_02_01_02Version4_16Rule100LinearPowerTimesQuadraticBinomialPowerClosedFormAsPrinted, tests])
      · exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩

end OSR.Rubi

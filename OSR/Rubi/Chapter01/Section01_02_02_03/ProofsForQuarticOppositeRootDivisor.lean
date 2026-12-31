module

public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedUnreleasedRules092To099AndVersion4_16Rules007To042OfPowersOfQuadraticBinomialAndQuartic
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Switch the stationary divisor at a shared factor

For `D = d + e x²` and `L = b ± √Δ + 2 c x²`, the identity
`2 c D - e L = 2 c d - e (b ± √Δ)` proves the same linear
combination on either root chart. At a zero of the printed divisor,
the opposite divisor is nonzero when `e` and `√Δ` are nonzero.
-/

namespace OSR.Rubi
namespace QuarticOppositeDivisor
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

abbrev base := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion
abbrev z := Expr.int
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (u : Expr) := Expr.pow u (z (-1))
abbrev squareExpr (u : Expr) := Expr.pow u (z 2)
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev x2 := squareExpr (v "x")
abbrev disc := add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev r := Expr.app2 .root disc (z 2)
abbrev c2 := mul (z 2) c
abbrev ne0 (u : Expr) : Condition := .ne u (z 0)
abbrev bm (sgn : ℤ) := add b (mul (z sgn) r)
abbrev ds (sgn : ℤ) := add (mul c2 d) (mul (mul (z (-1)) e) (bm sgn))
abbrev den (sgn : ℤ) := ne0 (ds sgn)
abbrev binomial := add d (mul e x2)
abbrev radicalExpr := Expr.app2 .root (add (add a (mul b x2)) (mul c (Expr.pow (v "x") (z 4)))) (z 2)
abbrev firstResidual := mul (z 1) (inv radicalExpr)
abbrev secondResidual (sgn : ℤ) := mul (add (bm sgn) (mul c2 x2)) (inv (mul binomial radicalExpr))
abbrev result (sgn : ℤ) := add (mul (mul c2 (inv (ds sgn))) (v "I1"))
  (mul (mul (mul (z (-1)) e) (inv (ds sgn))) (v "I2"))

end QuarticOppositeDivisor
open QuarticOppositeDivisor
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample


/-- The printed selectors do not require the optional coefficients to be nonzero. -/
def rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted : CalculusRule :=
  { rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
    id := base.id ++ "AsPrinted"
    conditions := [.gt disc (z 0), .ge c (z 0)] }

/-- The only guard needed by the displayed linear combination is its literal divisor. -/
def rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor : CalculusRule :=
  { rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with id := base.id ++ "AtWrittenDivisor", conditions := [den (-1)] }

/-- Use the other stationary root at a pole of the printed coefficients. -/
def rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor : CalculusRule :=
  { rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
    id := base.id ++ "AtOppositeDivisor"
    conditions := [den 1]
    result := result 1
    integrals := [("I1", firstResidual), ("I2", secondResidual 1)] }

/-- At zero slope the original denominator contains a constant binomial. -/
def rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial : CalculusRule :=
  { rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion with
    id := base.id ++ "AtConstantBinomial"
    conditions := [.eq e (z 0)]
    result := mul (inv d) (v "I1")
    integrals := [("I1", firstResidual)] }

private theorem other_divisor {K : Type} [Field K] [CharZero K] {c d e b r : K}
    (he : e ≠ 0) (hr : r ≠ 0) (h : 2*c*d + -1*e*(b + -1*r) = 0) :
    2*c*d + -1*e*(b + 1*r) ≠ 0 := by
  intro h'
  exact (mul_ne_zero (mul_ne_zero (by norm_num : (2 : K) ≠ 0) he) hr) (by linear_combination h - h')

private theorem signed_reduction {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (sgn : ℤ) :
    ReductionHoldsForAllExponents I P "x" [den sgn] base.body (result sgn) [("I1", firstResidual), ("I2", secondResidual sgn)] := by
  have hlin : isLinearInIntegrals "x" ["I1", "I2"] (result sgn) = true := by
    simp [result, ds, bm, r, disc, c2, isLinearInIntegrals, Expr.variesWith, Expr.varList, isConstantCoefficient]
  refine L.reductionHolds_of_linear_combination hlin fun env hc x hF => ?_
  simp only [base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, den, ds, bm, result, firstResidual, secondResidual, ne0, binomial, radicalExpr,
    c2, r, disc, squareExpr, inv, v, z, add, mul, a, b, c, d, e, x2,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue,
    assignmentWithIntegrals, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, one_mul] at hc hF ⊢
  obtain ⟨hRoot, hDiv⟩ := hc
  obtain ⟨hQ, hF⟩ := hF
  have hD := left_ne_zero_of_mul hF
  have hW := right_ne_zero_of_mul hF
  refine ⟨by tauto, by tauto, ?_⟩
  generalize I.root (env "a" + env "b" * x^2 + env "c" * x^4) 2 = radical at *
  generalize I.root (env "b"^2 + -1*4*env "a"*env "c") 2 = root at *
  have hd : env "c" * env "d" * 2 - env "e" * env "b" - env "e" * ↑sgn * root ≠ 0 := by
    convert hDiv using 1; ring
  ring_nf
  field_simp [hd]; ring

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_real : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.HoldsForAllExponents .real :=
  signed_reduction InterpretationLaws.real (-1)

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor_holds_complex : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    signed_reduction (InterpretationLaws.turned_of_pos _ h0 h1) (-1)

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor_holds_real : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor.HoldsForAllExponents .real :=
  signed_reduction InterpretationLaws.real 1

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor_holds_complex : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    signed_reduction (InterpretationLaws.turned_of_pos _ h0 h1) 1


private theorem constant_reduction {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" [.eq e (z 0)] base.body (mul (inv d) (v "I1")) [("I1", firstResidual)] := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, firstResidual, radicalExpr, d, e, v, z, mul, inv, a, b, c,
    AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals,
    List.map_cons, List.map_nil, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Int.reduceNeg, Int.reduceLT, forall_const,
    zpow_neg_one, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, one_mul] at hc hF ⊢
  simp only [hc, zero_mul, add_zero] at hF ⊢
  exact ⟨⟨hF.1, right_ne_zero_of_mul hF.2⟩, left_ne_zero_of_mul hF.2, (mul_inv _ _).symm⟩

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial_holds_real : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial.HoldsForAllExponents .real :=
  constant_reduction InterpretationLaws.real

theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial_holds_complex : rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_turned (by decide) fun _ h0 h1 =>
    constant_reduction (InterpretationLaws.turned_of_pos _ h0 h1)

private def shared {K : Type} [Ring K] (s : String) : K :=
  if s = "a" then -2 else if s = "d" then -1 else 1

private theorem real_source_near : ∀ᶠ t : ℝ in 𝓝 2, 0 < -1+t^2 ∧ 0 < -2+t^2+t^4 := by
  have hD : ContinuousAt (fun t : ℝ => -1+t^2) 2 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => -2+t^2+t^4) 2 := by fun_prop
  exact (hD.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem complex_source_near : ∀ᶠ t : ℂ in 𝓝 2, (-1+t^2) ≠ 0 ∧ (-2+t^2+t^4) ∈ Complex.slitPlane := by
  have hD : ContinuousAt (fun t : ℂ => -1+t^2) 2 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => -2+t^2+t^4) 2 := by fun_prop
  exact (hD.eventually (isOpen_ne.mem_nhds (by norm_num))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (.inl (by norm_num))))

local macro "read_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, shared, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted, base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, intValue?_eq_some_iff, FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast,
    Function.update, assignmentWithIntegralValues])

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, shared, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted, base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, HasValueOffCuts, ConditionHoldsWithPrincipalValues,
    Function.update, assignmentWithIntegralValues, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.complex, PrincipalDomain.complex,
    evalWithPowers, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    intValue?_eq_some_iff, complex_sqrt_nine, show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]])

/-- The printed divisor vanishes with every written guard and a regular real source. -/
theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted_not_holds_real : ¬ rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted) rfl ?_ (shared : String → ℝ) 2 ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted, base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_real [and_true]
  · filter_upwards [real_source_near] with t ⟨ht, hq⟩
    read_real [ht.ne', hq.le, (Real.sqrt_pos.2 hq).ne']
  · intro Φ
    read_real [show Real.sqrt 9 = 3 by rw [show (9 : ℝ) = 3^2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- The same displayed result has no value on the complex principal-value domain. -/
theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted_not_holds_complex : ¬ rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted) rfl ?_ (shared : String → ℂ) 2 ?_ ?_ ?_
  · intro i hi
    simp only [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted, base, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · read_complex [and_true]
  · filter_upwards [complex_source_near] with t ⟨ht, hq⟩
    have hW : ComplexFunctions.sqrt (-2+t^2+t^4) ≠ 0 :=
      fun hz => Complex.slitPlane_ne_zero hq ((complex_sqrt_eq_zero _).1 hz)
    read_complex [ht, hq, hW, Complex.slitPlane_ne_zero hq]
  · intro Φ
    read_complex [and_true]

private theorem divisor_read_real (E : HeadInterpretation ℝ) (env : String → ℝ) (sign : ℤ)
    (hΔ : (CoverageReading.real E).condition env (.gt disc (z 0))) :
    (CoverageReading.real E).condition env (den sign) ↔
      2*env "c"*env "d" + -1*env "e"*(env "b" + (sign : ℝ) *
        Real.sqrt (env "b"^2 + -1*4*env "a"*env "c")) ≠ 0 := by
  have hp := hΔ.2.2
  have hd : 0 ≤ env "b"^2 + -1*4*env "a"*env "c" := by
    apply le_of_lt
    simpa [disc, v, z, squareExpr, add, mul, a, b, c, evalWithPowers, PowerExtension.realWithHeads,
      PowerExtension.real, Real.rpow_natCast, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hp
  have hd' : 4 * env "a" * env "c" ≤ env "b"^2 := by linarith
  simp [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, den, ne0, ds, bm, r, disc,
    v, z, squareExpr, add, mul, c2, a, b, c, d, e, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real,
    Real.rpow_natCast, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, hd', show ∃ n : ℤ, (2 : ℝ) = n ∧ (n < 0 → env "b" ≠ 0) from ⟨2, by norm_num, by omega⟩]

/-- At a source point satisfying the registered written guards, one of the two root choices is usable. -/
theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial] .real := by
  refine ⟨by simp, ?_, ⟨.none, (shared : String → ℝ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_real [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [real_source_near] with t ⟨ht, hq⟩
    read_real [CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      ht.ne', hq.le, (Real.sqrt_pos.2 hq).ne']
  · intro E _ env t ht
    have hΔ := ht.1 (.gt disc (z 0)) (by simp [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = .eq e (z 0) := List.mem_singleton.1 hk
      simp [hk', CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, v, z, e, he]
    have he' : env "e" ≠ 0 := he
    let rad : ℝ := env "b"^2 + -1*4*env "a"*env "c"
    have hpos : 0 < rad := by
      simpa [rad, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        disc, a, b, c, v, z, add, mul, squareExpr, PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hΔ.2.2
    have hroot := (Real.sqrt_pos.2 hpos).ne'
    by_cases hp : (CoverageReading.real E).condition env (den (-1))
    · refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = den (-1) := List.mem_singleton.1 hk
      simpa [hk'] using hp
    · have hz : 2*env "c"*env "d" + -1*env "e"*(env "b" + -1*Real.sqrt rad) = 0 := by
        apply not_ne_iff.mp
        intro hn
        exact hp ((divisor_read_real E env (-1) hΔ).2 (by simpa [rad] using hn))
      have hm := (divisor_read_real E env 1 hΔ).2 (by simpa [rad] using other_divisor he' hroot hz)
      refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = den 1 := List.mem_singleton.1 hk
      simpa [hk'] using hm

private theorem divisor_read_complex (E : HeadInterpretation ℂ) (env : String → ℂ) (sign : ℤ) :
    (CoverageReading.complex E).condition env (den sign) ↔
      2*env "c"*env "d" + -1*env "e"*(env "b" + (sign : ℂ) *
        ComplexFunctions.sqrt (env "b"^2 + -1*4*env "a"*env "c")) ≠ 0 := by
  simp only [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, den, ne0, ds, bm, r, disc,
    v, z, squareExpr, add, mul, c2, a, b, c, d, e, evalWithPowers, eval_int_two_pow, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, Int.cast_zero, true_and, and_true]
  simp [PrincipalDomain.complex, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Expr.variesWith, Expr.varList, intValue?_eq_some_iff]

/-- At a source point satisfying the registered written guards, one of the two root choices is usable. -/
theorem rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted [] [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor, rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial] .complex := by
  refine ⟨by simp, ?_, ⟨.none, (shared : String → ℂ), 2, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads]
  · filter_upwards [complex_source_near] with t ⟨ht, hq⟩
    have hW : ComplexFunctions.sqrt (-2+t^2+t^4) ≠ 0 :=
      fun hz => Complex.slitPlane_ne_zero hq ((complex_sqrt_eq_zero _).1 hz)
    read_complex [CoverageReading.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
      ht, hq, hW, Complex.slitPlane_ne_zero hq]
  · intro E _ env t ht
    have hΔ := ht.1 (.gt disc (z 0)) (by simp [rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAsPrinted])
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtConstantBinomial, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = .eq e (z 0) := List.mem_singleton.1 hk
      simp [hk', CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, v, z, e, he]
    have he' : env "e" ≠ 0 := he
    let rad : ℂ := env "b"^2 + -1*4*env "a"*env "c"
    have hlt : FieldInterpretation.complex.lt 0 rad := by
      simpa [rad, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        disc, a, b, c, v, z, add, mul, squareExpr, eval_int_two_pow, PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, FieldInterpretation.withHeadInterpretation] using hΔ.2.2
    have hroot : ComplexFunctions.sqrt rad ≠ 0 := by
      intro hz
      have hzero := (complex_sqrt_eq_zero _).1 hz
      exact (lt_irrefl (0 : ℝ)) (by simpa [hzero] using hlt.2.2)
    by_cases hp : (CoverageReading.complex E).condition env (den (-1))
    · refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtWrittenDivisor, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = den (-1) := List.mem_singleton.1 hk
      simpa [hk'] using hp
    · have hz : 2*env "c"*env "d" + -1*env "e"*(env "b" + -1*ComplexFunctions.sqrt rad) = 0 := by
        apply not_ne_iff.mp
        intro hn
        exact hp ((divisor_read_complex E env (-1)).2 (by simpa [rad] using hn))
      have hm := (divisor_read_complex E env 1).2 (by simpa [rad] using other_divisor he' hroot hz)
      refine ⟨rubi01_02_02_03UnreleasedRule094OneOverProductOfQuadraticBinomialAndSqrtQuarticTrinomialExpansionAtOppositeDivisor, by simp, ?_, ht.2⟩
      intro k hk
      have hk' : k = den 1 := List.mem_singleton.1 hk
      simpa [hk'] using hm

end OSR.Rubi

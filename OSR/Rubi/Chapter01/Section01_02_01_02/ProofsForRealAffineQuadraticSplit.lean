module

public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.RealAffineQuadraticSplit
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealRootSigns
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-! # Two quadratic binomial rewrites on their full real source -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.RealAffineQuadraticSplit Filter Topology

namespace RealAffineQuadraticCharts

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev power := Expr.pow
abbrev inv (A : Expr) := power A (z (-1))
abbrev squareExpr (A : Expr) := power A (z 2)
abbrev lin := add (v "d") (mul (v "e") (v "x"))
abbrev quad := add (v "a") (mul (v "c") (squareExpr (v "x")))
abbrev source := mul (power lin (v "m")) (power quad (v "p"))
abbrev balance : Condition := .eq (add (mul (v "c") (squareExpr (v "d"))) (mul (v "a") (squareExpr (v "e")))) (z 0)
abbrev admissibleOrder : Condition := .or (.int (v "m")) (.gt (v "d") (z 0))
abbrev orderTests : List Condition := [.nint (v "p"), admissibleOrder,
  .or (.ge (z 0) (v "m")) (.or (.nint (v "m")) (.nint (mul (z 3) (v "p")))),
  .or (.ge (z 0) (v "m")) (.or (.nint (v "m")) (.nint (mul (z 4) (v "p"))))]
abbrev signedTests (positive : Bool) : List Condition :=
  balance :: (if positive then [.gt (v "a") (z 0)] else []) ++ orderTests

def cofactor (moving : Bool) : Expr :=
  if moving then mul (mul (v "c") (inv (v "e")))
    (add (v "x") (mul (z (-1)) (mul (v "d") (inv (v "e")))))
  else mul (v "a") (inv (v "d"))

def splitResidual (moving : Bool) : Expr :=
  mul (power (.app1 .abs lin) (add (v "m") (v "p")))
    (power (.app1 .abs (cofactor moving)) (v "p"))

def factor (moving : Bool) : Expr := mul source (inv (splitResidual moving))

def splitRule (r : CalculusRule) (moving : Bool) : CalculusRule :=
  {r with
    id := r.id ++ (if moving then "ByAffineMagnitudes" else "WithConstantFactor"),
    conditions := balance :: (if moving then [.ne (v "e") (z 0)] else [.eq (v "e") (z 0), .ne (v "d") (z 0)]),
    result := mul (factor moving) (v "I1"), integrals := [("I1", splitResidual moving)],
    offCutComplex := [], offCutReal := [], excluded := []}

end RealAffineQuadraticCharts

open RealAffineQuadraticCharts

local macro "read_binomial" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, witness, signedTests, orderTests, admissibleOrder, balance,
    Function.update, Expr.closed, FieldInterpretation.real, intValue?_eq_some_iff, half_not_int, zero_int, two_int])

/-- Written selectors, without the proof's additional logarithm or divisor tests. -/
def rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:49"
    conditions := signedTests true, offCutComplex := [] }

/-- The residual raises the negative second factor to the noninteger order. -/
theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted) rfl witness 0
    ?_ ?_ ("I1", rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.integrals[0]!.2) ?_ ?_
  · read_binomial [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted]
  · filter_upwards [witness_neighborhood] with t ⟨hL, hQ⟩
    have hL' : -1+t ≠ 0 := hL.ne
    have hQ' : 0 < 1 + -1 * t^2 := by linarith
    read_binomial [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting, hL', hQ, hQ']
    exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  · simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]
  · read_binomial [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting]

/-- Keep the exact written integrand, with a residual built from magnitudes. -/
def rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes : CalculusRule := splitRule rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting true

/-- When the slope vanishes, the balance forces a constant quadratic. -/
def rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor : CalculusRule := splitRule rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting false

/-- Written selectors, without the proof's additional logarithm or divisor tests. -/
def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  { rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:51"
    conditions := signedTests false, offCutComplex := [] }

/-- The residual raises the negative second factor to the noninteger order. -/
theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real : ¬ rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted) rfl witness 0
    ?_ ?_ ("I1", rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.integrals[0]!.2) ?_ ?_
  · read_binomial [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted]
  · filter_upwards [witness_neighborhood] with t ⟨hL, hQ⟩
    have hL' : -1+t ≠ 0 := hL.ne
    have hQ' : 0 < 1 + -1 * t^2 := by linarith
    read_binomial [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, hL', hQ, hQ']
    exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  · simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]
  · read_binomial [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting]

/-- Keep the exact written integrand, with a residual built from magnitudes. -/
def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes : CalculusRule := splitRule rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting true

/-- When the slope vanishes, the balance forces a constant quadratic. -/
def rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor : CalculusRule := splitRule rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting false

private theorem split_holds (r : CalculusRule) (moving : Bool)
    (hs : r.shape = .antiderivRec) (hx : r.x = "x") (hb : r.body = source) :
    (splitRule r moving).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simp only [splitRule, CalculusRule.HoldsOffAllCuts, hs, hx, hb, factor]
  refine InterpretationLaws.real.reduction_holds_of_factor_values ⟨by decide, ?_⟩ ?_
  · cases moving <;> decide
  intro env hc t ht
  let L (x : ℝ) := env "d"+env "e"*x
  let Q (x : ℝ) := env "a"+env "c"*x^2
  let S (x : ℝ) := if moving then env "c"*(env "e")⁻¹*(x + -1*(env "d"*(env "e")⁻¹))
    else env "a"*(env "d")⁻¹
  have hbal : env "c"*(env "d")^2 + env "a"*(env "e")^2 = 0 := by
    simpa [balance, ConditionHolds, TermIsDefined, exprValue] using hc.1
  have hguard : if moving then env "e" ≠ 0 else env "e" = 0 ∧ env "d" ≠ 0 := by
    cases moving <;> simpa [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2
  have ht' : PowerExtension.real.powDefined (L t) (env "m") ∧
      PowerExtension.real.powDefined (Q t) (env "p") := by
    simpa [source, lin, quad, TermIsDefined, Expr.closed, exprValue, Function.update, L, Q] using ht
  obtain ⟨K, hK⟩ := eventually_split (S := S) (by fun_prop) (by fun_prop)
    (factorization env moving hbal hguard) ht'.1 ht'.2
  refine ⟨K, ?_⟩
  filter_upwards [hK] with x ⟨hL, hS, hEq, hDiv⟩ hF
  have hR : 0 < |L x| ^ (env "m"+env "p") * |S x| ^ env "p" :=
    mul_pos (Real.rpow_pos_of_pos hL _) (Real.rpow_pos_of_pos hS _)
  have dL : PowerExtension.real.powDefined |L x| (env "m"+env "p") :=
    (real_pow_defined_iff _ _).2 (.inl hL)
  have dS : PowerExtension.real.powDefined |S x| (env "p") :=
    (real_pow_defined_iff _ _).2 (.inl hS)
  have eqK := hDiv
  rw [div_eq_mul_inv] at eqK
  have dR : TermIsDefined .real .real (Function.update env "x" x) (splitResidual moving) := by
    cases moving <;>
      simp only [splitResidual, lin, cofactor, TermIsDefined, exprValue, Expr.closed,
        Function.update, real_abs_defined, real_interpretation_abs_eq, Bool.false_eq_true, ite_false, ite_true] <;>
      norm_num <;>
      simp only [S, L, Bool.false_eq_true, ite_false, ite_true, zpow_neg, zpow_one] at dL dS hguard <;>
      refine ⟨dL, (by first | exact hguard.2 | exact hguard), ?_⟩ <;>
      simpa [abs_mul] using dS
  have vR : exprValue .real .real (Function.update env "x" x) (splitResidual moving) =
      |L x| ^ (env "m" + env "p") * |S x| ^ env "p" := by
    cases moving <;>
      simp only [splitResidual, lin, cofactor, exprValue, Function.update, real_interpretation_abs_eq,
        Toolkit.real_pow_eq, L, S, Bool.false_eq_true, ite_false, ite_true] <;> norm_num
  have vF : exprValue .real .real (Function.update env "x" x) source = L x ^ env "m" * Q x ^ env "p" := by
    simp only [source, lin, quad, exprValue, Function.update, Toolkit.real_pow_eq, L, Q]
    norm_num
  refine ⟨⟨dR, trivial⟩, ⟨hF, dR, fun _ => ?_⟩, ?_, ?_⟩
  · rw [vR]
    exact hR.ne'
  · change exprValue .real .real (Function.update env "x" x) source *
      (exprValue .real .real (Function.update env "x" x) (splitResidual moving)) ^ (-1 : ℤ) = K
    rw [vF, vR, zpow_neg, zpow_one]
    exact eqK
  · rw [vR, vF, ← hEq]

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes_holds_real :
    rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes.HoldsForAllExponents .real :=
  split_holds rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting true rfl rfl rfl

theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor_holds_real :
    rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor.HoldsForAllExponents .real :=
  split_holds rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting false rfl rfl rfl

/-- The split keeps every written source point, including when either
intercept or slope is zero. Both cannot vanish on the source domain. -/
theorem rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_binomial [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [witness_neighborhood] with x ⟨hL, hQ⟩
    have hL' : -1+x ≠ 0 := hL.ne
    have hQ' : 0 < 1 + -1*x^2 := by linarith
    read_binomial [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, hL', hQ, hQ']
    exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  · intro E _ env t ht
    have hbal := ht.1 balance (by simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, signedTests])
    have hd (he : env "e" = 0) : env "d" ≠ 0 := by
      intro hz
      have hsrc := ht.2.self_of_nhds
      simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewriting, CoverageReading.real, DefinedWithPowers, evalWithPowers,
        Expr.closed, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        FieldInterpretation.real, he, hz, real_powDefined_iff] at hsrc
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor, by simp, ?_, ht.2⟩
      intro c hc
      simp [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor, splitRule] at hc
      rcases hc with h | h | h
      · subst c
        exact hbal
      · subst c
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using he⟩
      · subst c
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using hd he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, by simp, ?_, ht.2⟩
      intro c hc
      simp only [rubi01_02_01_02Version4_16Rule049LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, splitRule, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hbal
      · exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using he⟩

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes_holds_real :
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes.HoldsForAllExponents .real :=
  split_holds rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting true rfl rfl rfl

theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor_holds_real :
    rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor.HoldsForAllExponents .real :=
  split_holds rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting false rfl rfl rfl

/-- The split keeps every written source point, including when either
intercept or slope is zero. Both cannot vanish on the source domain. -/
theorem rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted [] [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro z (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_binomial [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, CoverageReading.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · filter_upwards [witness_neighborhood] with x ⟨hL, hQ⟩
    have hL' : -1+x ≠ 0 := hL.ne
    have hQ' : 0 < 1 + -1*x^2 := by linarith
    read_binomial [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, CoverageReading.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, hL', hQ, hQ']
    exact (sq_lt_one_iff_abs_lt_one _).1 (by linarith)
  · intro E _ env t ht
    have hbal := ht.1 balance (by simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, signedTests])
    have hd (he : env "e" = 0) : env "d" ≠ 0 := by
      intro hz
      have hsrc := ht.2.self_of_nhds
      simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewriting, CoverageReading.real, DefinedWithPowers, evalWithPowers,
        Expr.closed, Function.update, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        FieldInterpretation.real, he, hz, real_powDefined_iff] at hsrc
    by_cases he : env "e" = 0
    · refine ⟨rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor, by simp, ?_, ht.2⟩
      intro c hc
      simp [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingWithConstantFactor, splitRule] at hc
      rcases hc with h | h | h
      · subst c
        exact hbal
      · subst c
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using he⟩
      · subst c
        exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using hd he⟩
    · refine ⟨rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, by simp, ?_, ht.2⟩
      intro c hc
      simp only [rubi01_02_01_02Version4_16Rule051LinearPowerTimesQuadraticBinomialPowerRewritingByAffineMagnitudes, splitRule, ite_true, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact hbal
      · exact ⟨trivial, trivial, by simpa [v, z, evalWithPowers] using he⟩

end OSR.Rubi

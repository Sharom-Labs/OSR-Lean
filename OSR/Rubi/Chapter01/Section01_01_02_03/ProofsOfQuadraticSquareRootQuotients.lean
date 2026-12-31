module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ExpandedFactors
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# The opposite-sign quadratic square-root charts

The printed rewrite can lose a regular real chart by dividing a positive
radicand by a negative constant. A single root of the unnormalized
quotient does not have that restriction.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace OppositeQuadraticSquareRoots
abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev root (e : Expr) := Expr.app2 .root e (.int 2)
abbrev sq (e : Expr) := Expr.pow e (.int 2)
abbrev quad (a b : String) (x : Expr) := add (v a) (mul (v b) (sq x))
abbrev nz (s : String) := Condition.ne (v s) (.int 0)
abbrev balance : Condition := .eq (add (mul (v "b") (v "c")) (mul (v "a") (v "d"))) (.int 0)
end OppositeQuadraticSquareRoots

open OppositeQuadraticSquareRoots


def rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  { rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting with
    id := rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.id ++ "AsPrinted"
    offCutComplex := []
    conditions := [balance, .or (.ge (mul (v "a") (v "c")) (.int 0)) (.ge (.int 0) (mul (v "a") (v "b")))] }

noncomputable def rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []


private theorem source_quadratics_positive_near {a b c d t : ℝ}
    (hA : 0 < a + b * t ^ 2) (hC : 0 < c + d * t ^ 2) :
    ∀ᶠ x in 𝓝 t, 0 < a + b * x ^ 2 ∧ 0 < c + d * x ^ 2 :=
  ((show ContinuousAt (fun x : ℝ => a + b * x ^ 2) t by fun_prop).eventually (lt_mem_nhds hA)).and
    ((show ContinuousAt (fun x : ℝ => c + d * x ^ 2) t by fun_prop).eventually (lt_mem_nhds hC))

/-- At `x=2` the first normalized radicand is `-3`, while both source
radicands are positive. The printed exceptional-pattern test is satisfied. -/
theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := HeadInterpretation.none
  let env : String → ℝ := fun k => if k = "a" then -1 else 1
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted) rfl env 2 ?_ ?_
    rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.integrals.head! (by simp [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.head!]) ?_
    (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads]))
  · real_defined [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, balance, mul, v, add, nz, env,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · have hN := source_quadratics_positive_near (a := -1) (b := 1) (c := 1) (d := 1) (t := 2)
      (by norm_num) (by norm_num)
    filter_upwards [hN] with x hx
    have hxA : 1 ≤ |x| := by
      by_contra! h
      nlinarith [sq_abs x, abs_nonneg x, mul_pos (sub_pos.2 h) (show 0 < 1 + |x| by positivity)]
    have hxC : 0 < 1 + x ^ 2 := by positivity
    have hne : FieldInterpretation.real.root (1 + x ^ 2) 2 ≠ 0 := (Real.sqrt_pos.2 hxC).ne'
    real_defined [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, Function.update, hx.1, hx.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      hxA, hxC.le, hne]
  · real_defined [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, List.head!, Function.update,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- Collapse the two real roots to a single root of a quotient. This needs
no sign selector on the coefficients; it preserves the source domain. -/
def rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot : CalculusRule :=
  { rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted with
    id := rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.id ++ "AsOneRoot"
    conditions := []
    result := .var "I1"
    integrals := [("I1", root (mul (quad "a" "b" (v "x")) (inv (quad "c" "d" (v "x"))))) ]
    description := "Combine the real square-root ratio as one root" }

def rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot_holds_real :
    rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot.heads], fun E _ => ?_⟩
  refine reductionHoldsForAllExponents_of_same_value (n := "I1") (x := "x") (by decide) fun env _ x hf => ?_
  let L := InterpretationLaws.realWithHeads E
  have hf := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hf
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
  simp only [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, OppositeQuadraticSquareRoots.root, OppositeQuadraticSquareRoots.quad, OppositeQuadraticSquareRoots.sq,
    OppositeQuadraticSquareRoots.add, OppositeQuadraticSquareRoots.mul, OppositeQuadraticSquareRoots.inv, OppositeQuadraticSquareRoots.v] at hf ⊢
  read_rule at hf ⊢
  generalize env "a" + env "b" * x ^ 2 = u at hf ⊢
  generalize env "c" + env "d" * x ^ 2 = z at hf ⊢
  rcases hf with ⟨hu, hz, hroot⟩
  change FieldInterpretation.real.rootDefined u 2 at hu
  rw [real_rootDefined_iff] at hu
  change √z ≠ 0 at hroot
  have hp := Real.sqrt_ne_zero'.1 hroot
  refine ⟨⟨hp.ne', ?_⟩, ?_⟩
  · change FieldInterpretation.real.rootDefined (u * z⁻¹) 2
    exact (real_rootDefined_iff _).2 (div_nonneg hu hp.le)
  · change √(u * z⁻¹) = √u * (√z)⁻¹
    rw [← div_eq_mul_inv, Real.sqrt_div hu, div_eq_mul_inv]

/-- Every regular point of the written source admits the root-of-quotient reduction. -/
theorem rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsOneRoot] .real := by
  let E : HeadInterpretation ℝ := .none
  let env : String → ℝ := fun k => if k = "a" then -1 else 1
  refine ⟨by simp, ?_, ⟨E, env, 2, by simp [HeadInterpretation.Admits, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro v hv
    obtain rfl := List.mem_singleton.1 hv
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, balance, mul, v, add, nz, env,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · simp only [CoverageReading.real]
    have hN := source_quadratics_positive_near (a := -1) (b := 1) (c := 1) (d := 1) (t := 2)
      (by norm_num) (by norm_num)
    filter_upwards [hN] with x hx
    have hxA : 1 ≤ |x| := by
      by_contra! h
      nlinarith [sq_abs x, abs_nonneg x, mul_pos (sub_pos.2 h) (show 0 < 1 + |x| by positivity)]
    have hxC : 0 < 1 + x ^ 2 := by positivity
    have hne : FieldInterpretation.real.root (1 + x ^ 2) 2 ≠ 0 := (Real.sqrt_pos.2 hxC).ne'
    real_defined [rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewritingAsPrinted, rubi01_01_02_03Rule053SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, env, Function.update, hx.1, hx.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      hxA, hxC.le, hne]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, fun c hc => False.elim (List.not_mem_nil hc), h.2⟩

end OSR.Rubi

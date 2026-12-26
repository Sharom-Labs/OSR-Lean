module

public import OSR.Toolkit.AnalyticPowerExpressions
public import OSR.Toolkit.LocallyConstantScale

@[expose] public section

/-! # Scaled powers across the complex cut of `x` -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

local notation "xE" => Expr.var "x"
local notation "mE" => Expr.var "m"
local notation "cE" => Expr.var "c"
local notation "cxE" => Expr.app2 OSR.BinaryOperation.mul cE xE
local notation "kE" => Expr.fn "k" (Expr.args [mE])
local notation "qE" => fracPart "k" mE
local notation "scaleFactor" => Expr.app2 OSR.BinaryOperation.mul
  (Expr.app2 OSR.BinaryOperation.mul (Expr.pow cE kE) (Expr.pow cxE qE)) (Expr.pow (Expr.pow xE qE) (Expr.int (-1)))
def scaledXOldConditions : List Condition :=
  [.int kE, .or (.int mE) (.defined (.app1 .ln cE)), .ne cE (.int 0)]

/-- The printed scale factor and residual extend to the cut of `x` for integer `m`. -/
def scaledXIntegralConditions : List Condition := [.int kE, .int mE, .ne cE (.int 0)]

def timesFactors (base : Expr) (factors : List Expr) : Expr :=
  factors.foldl (.app2 .mul) base

private theorem timesFactors_analytic {base : Expr} {factors : List Expr}
    (hb : AnalyticPowerExpression "x" base) (hd : ∀ d ∈ factors, AnalyticPowerExpression "x" d) :
    AnalyticPowerExpression "x" (timesFactors base factors) := by
  induction factors generalizing base with
  | nil => exact hb
  | cons d ds ih =>
    exact ih (.mul hb (hd d (by simp))) fun e he => hd e (List.mem_cons_of_mem d he)

private theorem timesFactors_defined {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (ρ : String → ℂ) (base : Expr) (factors : List Expr) :
    DefinedWithPowers I P ρ (timesFactors base factors) ↔
      DefinedWithPowers I P ρ base ∧ (∀ d ∈ factors, DefinedWithPowers I P ρ d) := by
  induction factors generalizing base with
  | nil => simp [timesFactors]
  | cons d ds ih =>
    change DefinedWithPowers I P ρ (timesFactors (.app2 .mul base d) ds) ↔ _
    rw [ih]
    change ((DefinedWithPowers I P ρ base ∧ DefinedWithPowers I P ρ d) ∧ _) ↔ _
    simp only [List.forall_mem_cons, and_assoc]

/-- Extend a scaled-power reduction using its old theorem and a certificate for
its unchanged factors. No cut of those factors or poles are filled in. -/
theorem scaled_reduction_across_x_cut (E : HeadInterpretation ℂ) (ds : List Expr)
    (hD : ∀ d ∈ ds, AnalyticPowerExpression "x" d) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    BranchCutsAreThin I P "x" scaledXOldConditions (timesFactors (.pow cxE mE) ds) [xE] →
    ReductionHoldsForAllExponents I P "x" scaledXOldConditions (undefinedOnBranchCutsOf (timesFactors (.pow cxE mE) ds) [xE])
      (.app2 .mul scaleFactor (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] →
    ReductionHoldsForAllExponents I P "x" scaledXIntegralConditions (timesFactors (.pow cxE mE) ds)
      (.app2 .mul scaleFactor (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] := by
  dsimp only
  intro hthin hold
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hF : AnalyticPowerExpression "x" (timesFactors (.pow cxE mE) ds) := by
    exact timesFactors_analytic (.pow (.mul (.parameter (by decide)) .independentVariable) (by decide)) hD
  have hH : AnalyticPowerExpression "x" (timesFactors (.pow xE mE) ds) := by
    exact timesFactors_analytic (.pow .independentVariable (by decide)) hD
  refine reduction_holds_across_thin_complex_cuts_of_analytic_power_expressions (by decide) hF
    (by analytic_power_expression) hH ?_ hthin hold ?_
  · intro env hc c hm
    refine (L.conditionHoldsWithPowers_iff_conditionHolds env c).2 ?_
    simp only [scaledXOldConditions, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hc.1
    · exact Or.inl hc.2.1
    · exact hc.2.2.1
  · intro env hc t hf
    let ρ := Function.update env "x" t
    have hm : ∃ j : ℤ, env "m" = j := hc.2.1.2
    have hkc : ConditionHolds I P env (.int kE) := hc.1
    obtain ⟨k, hk⟩ := L.fracPart_spec hkc (by decide)
    obtain ⟨g1,g2,g3,g4⟩ := hk t
    have hd : P.powDefined (env "c" * t) (env "m") ∧ (∀ d ∈ ds, DefinedWithPowers I P ρ d) := by
      rw [timesFactors_defined] at hf
      simpa [DefinedWithPowers, evalWithPowers, Expr.closed, ρ, Function.update_of_ne (by decide : "m" ≠ "x"),
        Function.update_of_ne (by decide : "c" ≠ "x")] using hf
    have hs := L.pow.ne_zero _ _ hd.1
    have hc0 := left_ne_zero_of_mul hs
    have ht0 := right_ne_zero_of_mul hs
    have hc' : ρ "c" = env "c" := by simp [ρ, Function.update_of_ne (by decide : "c" ≠ "x")]
    have hx' : ρ "x" = t := Function.update_self ..
    have hv : exprValue I P ρ cxE = env "c" * t := by simp [exprValue, hc', hx']
    obtain ⟨j, hj⟩ := hm
    have hq : exprValue I P env mE + (k : ℂ) = ((j+k : ℤ):ℂ) := by
      change env "m" + (k : ℂ) = _
      rw [hj, Int.cast_add]
    obtain ⟨hcK, -⟩ := L.exprValue_pow_integer_valued_function (a := cE) g1 g2 trivial (by simpa [exprValue,hc'] using hc0)
    have hcx := (g3 cxE).2 ⟨⟨trivial,trivial⟩, by rw [hv,hq]; exact L.pow.int_defined _ _ hs⟩
    have hx := (g3 xE).2 ⟨trivial, by rw [show exprValue I P ρ xE = t from hx', hq]; exact L.pow.int_defined _ _ ht0⟩
    have hxq : exprValue I P ρ (.pow xE qE) ≠ 0 := by
      rw [g4, show exprValue I P ρ xE = t from hx', hq, L.pow.pow_int]
      exact zpow_ne_zero _ ht0
    refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ scaleFactor).2.2
      ⟨⟨hcK,hcx⟩,termIsDefined_inv.1.2 ⟨hx,hxq⟩⟩, ?_⟩
    rw [timesFactors_defined]
    have hxm := L.pow.int_defined t j ht0
    simp only [DefinedWithPowers, Expr.closed, evalWithPowers, false_and, false_or, true_and, ρ, Function.update_self,
      Function.update_of_ne (by decide : "m" ≠ "x"), hj]
    exact ⟨.inr hxm,hd.2⟩

end OSR.Toolkit

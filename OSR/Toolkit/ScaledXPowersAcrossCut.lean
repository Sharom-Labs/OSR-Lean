module

public import OSR.Toolkit.AnalyticPowerExpressions
public import OSR.Toolkit.LocallyConstantScale
import OSR.Toolkit.LocallyConstantBases

@[expose] public section

/-! # Scaled powers across the complex cut of `x` -/

namespace OSR.Toolkit

open OSR.Calculus OSR.FractionalPower

local notation "xE" => Expr.var "x"
local notation "mE" => Expr.var "m"
local notation "cE" => Expr.var "c"
local notation "cxE" => Expr.app2 OSR.BinaryOperation.mul cE xE
local notation "kE" => Expr.fn "k" (Expr.args [mE])
/-- The printed quotient for splitting `(a*x)^m`. -/
def scaledXFactor (a key : String) : Expr :=
  let q := fracPart key mE
  let ax := Expr.app2 .mul (.var a) xE
  .app2 .mul (.app2 .mul (.pow (.var a) (.fn key (.args [mE]))) (.pow ax q))
    (.pow (.pow xE q) (.int (-1)))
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
theorem scaled_reduction_across_x_cut_of_conditions (E : HeadInterpretation ℂ) (a key : String)
    (ha : a ≠ "x") (hI : a ≠ "I1") (ds ts : List Expr) (hD : ∀ d ∈ ds, AnalyticPowerExpression "x" d)
    (hT : ∀ d ∈ ts, AnalyticPowerExpression "x" d)
    {old new : List Condition} :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let ax := Expr.app2 .mul (.var a) xE
    (∀ env : String → ℂ, AllConditionsHold I P env new → ∀ c ∈ old, ConditionHoldsWithPowers I P env c) →
    (∀ env : String → ℂ, AllConditionsHold I P env new → ConditionHolds I P env (.int mE)) →
    (∀ env : String → ℂ, AllConditionsHold I P env new → ConditionHolds I P env (.int (.fn key (.args [mE])))) →
    (∀ env : String → ℂ, AllConditionsHold I P env new → ∀ t : ℂ,
      (∀ d ∈ ds, DefinedWithPowers I P (Function.update env "x" t) d) →
      ∀ d ∈ ts, DefinedWithPowers I P (Function.update env "x" t) d) →
    BranchCutsAreThin I P "x" old (timesFactors (.pow ax mE) ds) [xE] →
    ReductionHoldsForAllExponents I P "x" old (undefinedOnBranchCutsOf (timesFactors (.pow ax mE) ds) [xE])
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ts)] →
    ReductionHoldsForAllExponents I P "x" new (timesFactors (.pow ax mE) ds)
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ts)] := by
  dsimp only
  intro hcs hm hk htransfer hthin hold
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let ax := Expr.app2 .mul (.var a) xE
  have hax : AnalyticPowerExpression "x" ax := .mul (.parameter (by simpa [Expr.varList] using Ne.symm ha)) .independentVariable
  have hF : AnalyticPowerExpression "x" (timesFactors (.pow ax mE) ds) :=
    timesFactors_analytic (.pow hax (by decide)) hD
  have hH : AnalyticPowerExpression "x" (timesFactors (.pow xE mE) ts) :=
    timesFactors_analytic (.pow .independentVariable (by decide)) hT
  have hqVars : "x" ∉ (fracPart key mE).varList := by simp [fracPart, Expr.varList, Expr.args]
  have hkVars : "x" ∉ (Expr.fn key (.args [mE])).varList := by simp [Expr.varList, Expr.args]
  have hC : AnalyticPowerExpression "x" (scaledXFactor a key) :=
    .mul (.mul (.pow (.parameter (by simpa [Expr.varList] using Ne.symm ha)) hkVars) (.pow hax hqVars))
      (.pow (.pow .independentVariable hqVars) (by decide))
  refine reduction_holds_across_thin_complex_cuts_of_analytic_power_expressions
    (by simp [scaledXFactor, containsNoIntegral, fracPart, Expr.varList, hI]) hF
    hC hH hcs hthin hold ?_
  intro env hc t hf
  let ρ := Function.update env "x" t
  have hm : ∃ j : ℤ, env "m" = j := (hm env hc).2
  have hkc : ConditionHolds I P env (.int (.fn key (.args [mE]))) := hk env hc
  obtain ⟨k, hk⟩ := L.fracPart_spec hkc (by decide)
  obtain ⟨g1,g2,g3,g4⟩ := hk t
  have hd : P.powDefined (env a * t) (env "m") ∧ (∀ d ∈ ds, DefinedWithPowers I P ρ d) := by
    rw [timesFactors_defined] at hf
    simpa [DefinedWithPowers, evalWithPowers, Expr.closed, ax, ρ, Function.update_of_ne (by decide : "m" ≠ "x"),
      Function.update_of_ne ha] using hf
  have hs := L.pow.ne_zero _ _ hd.1
  have hc0 := left_ne_zero_of_mul hs
  have ht0 := right_ne_zero_of_mul hs
  have hc' : ρ a = env a := by simp [ρ, Function.update_of_ne ha]
  have hx' : ρ "x" = t := Function.update_self ..
  have hv : exprValue I P ρ ax = env a * t := by simp [ax, exprValue, hc', hx']
  obtain ⟨j, hj⟩ := hm
  have hq : exprValue I P env mE + (k : ℂ) = ((j+k : ℤ):ℂ) := by
    change env "m" + (k : ℂ) = _
    rw [hj, Int.cast_add]
  obtain ⟨hcK, -⟩ := L.exprValue_pow_integer_valued_function (a := Expr.var a) g1 g2 trivial (by change ρ a ≠ 0; rwa [hc'])
  have hcx := (g3 ax).2 ⟨⟨trivial,trivial⟩, by rw [hv,hq]; exact L.pow.int_defined _ _ hs⟩
  have hx := (g3 xE).2 ⟨trivial, by rw [show exprValue I P ρ xE = t from hx', hq]; exact L.pow.int_defined _ _ ht0⟩
  have hxq : exprValue I P ρ (.pow xE (fracPart key mE)) ≠ 0 := by
    rw [g4, show exprValue I P ρ xE = t from hx', hq, L.pow.pow_int]
    exact zpow_ne_zero _ ht0
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff ρ (scaledXFactor a key)).2.2
    (show TermIsDefined I P ρ (scaledXFactor a key) from
      ⟨⟨hcK,hcx⟩,termIsDefined_inv.1.2 ⟨hx,hxq⟩⟩), ?_⟩
  rw [timesFactors_defined]
  have hxm := L.pow.int_defined t j ht0
  simp only [DefinedWithPowers, Expr.closed, evalWithPowers, false_and, false_or, true_and, ρ, Function.update_self,
    Function.update_of_ne (by decide : "m" ≠ "x"), hj]
  exact ⟨.inr hxm, htransfer env hc t hd.2⟩


/-- A common original condition list: integral `k(m)`, with either integral `m`
or a defined logarithm of `c`, and nonzero `c`. -/
theorem scaled_reduction_across_x_cut (E : HeadInterpretation ℂ) (ds : List Expr)
    (hD : ∀ d ∈ ds, AnalyticPowerExpression "x" d) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    BranchCutsAreThin I P "x" scaledXOldConditions (timesFactors (.pow cxE mE) ds) [xE] →
    ReductionHoldsForAllExponents I P "x" scaledXOldConditions (undefinedOnBranchCutsOf (timesFactors (.pow cxE mE) ds) [xE])
      (.app2 .mul (scaledXFactor "c" "k") (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] →
    ReductionHoldsForAllExponents I P "x" scaledXIntegralConditions (timesFactors (.pow cxE mE) ds)
      (.app2 .mul (scaledXFactor "c" "k") (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] := by
  let L := InterpretationLaws.complexWithHeads E
  refine scaled_reduction_across_x_cut_of_conditions E "c" "k" (by decide) (by decide) ds ds hD hD
    (fun env hc c hm => (L.conditionHoldsWithPowers_iff_conditionHolds env c).2 ?_)
    (fun _ hc => hc.2.1) (fun _ hc => hc.1) (fun _ _ _ h => h)
  simp only [scaledXOldConditions, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact hc.1
  · exact Or.inl hc.2.1
  · exact hc.2.2.1

def scaledXLogAlternative (a : String) : Condition :=
  .or (.int mE) (.defined (.app1 .ln (.var a)))

/-- Require integral `m`, replacing an old integral-or-log test if present. -/
def scaledXIntegralOrder (a : String) (cs : List Condition) : List Condition :=
  .int mE :: cs.filter (fun c => decide (c ≠ scaledXLogAlternative a))

/-- Drop the cut of `x` when `m` is integral, allowing the old rule to rewrite
its other factors so long as the rewritten ones are defined on the old domain. -/
theorem scaled_reduction_across_x_cut_of_integral_m_with_tail (E : HeadInterpretation ℂ) (a key : String)
    (ha : a ≠ "x") (hI : a ≠ "I1") (ds ts : List Expr) (hD : ∀ d ∈ ds, AnalyticPowerExpression "x" d)
    (hT : ∀ d ∈ ts, AnalyticPowerExpression "x" d)
    {cs : List Condition} (hk : .int (.fn key (.args [mE])) ∈ cs) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let ax := Expr.app2 .mul (.var a) xE
    (∀ env : String → ℂ, AllConditionsHold I P env (scaledXIntegralOrder a cs) → ∀ t : ℂ,
      (∀ d ∈ ds, DefinedWithPowers I P (Function.update env "x" t) d) →
      ∀ d ∈ ts, DefinedWithPowers I P (Function.update env "x" t) d) →
    BranchCutsAreThin I P "x" cs (timesFactors (.pow ax mE) ds) [xE] →
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf (timesFactors (.pow ax mE) ds) [xE])
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ts)] →
    ReductionHoldsForAllExponents I P "x" (scaledXIntegralOrder a cs) (timesFactors (.pow ax mE) ds)
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ts)] := by
  let L := InterpretationLaws.complexWithHeads E
  refine scaled_reduction_across_x_cut_of_conditions E a key ha hI ds ts hD hT ?_
    (fun _ hc => hc.1) ?_
  · intro env hc c h
    by_cases he : c = scaledXLogAlternative a
    · subst c
      exact (L.conditionHoldsWithPowers_iff_conditionHolds env _).2 (Or.inl hc.1)
    · exact L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2 c
        (List.mem_filter.2 ⟨h, decide_eq_true he⟩)
  · intro env hc
    exact (L.conditionHoldsWithPowers_iff_conditionHolds env _).1
      (L.conditionHoldsWithPowers_of_mem_of_allConditionsHold hc.2 _
        (List.mem_filter.2 ⟨hk, by simp [scaledXLogAlternative]⟩))

/-- Require integral `m` to drop the cut of `x`, with all other tests unchanged. -/
theorem scaled_reduction_across_x_cut_of_integral_m (E : HeadInterpretation ℂ) (a key : String)
    (ha : a ≠ "x") (hI : a ≠ "I1") (ds : List Expr) (hD : ∀ d ∈ ds, AnalyticPowerExpression "x" d)
    {cs : List Condition} (hk : .int (.fn key (.args [mE])) ∈ cs) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let ax := Expr.app2 .mul (.var a) xE
    BranchCutsAreThin I P "x" cs (timesFactors (.pow ax mE) ds) [xE] →
    ReductionHoldsForAllExponents I P "x" cs (undefinedOnBranchCutsOf (timesFactors (.pow ax mE) ds) [xE])
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] →
    ReductionHoldsForAllExponents I P "x" (scaledXIntegralOrder a cs) (timesFactors (.pow ax mE) ds)
      (.app2 .mul (scaledXFactor a key) (.var "I1")) [("I1", timesFactors (.pow xE mE) ds)] :=
  scaled_reduction_across_x_cut_of_integral_m_with_tail E a key ha hI ds ds hD hD hk (fun _ _ _ h => h)

end OSR.Toolkit

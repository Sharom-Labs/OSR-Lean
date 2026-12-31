module

public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules025To042WithPowersOfLinearAndQuadratic
public import OSR.Toolkit.AffineQuadraticOrderLowering
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Lower the order at the quadratic weight's printed pole

The balanced result divides by `m+2p+2`. The alternative differentiates
one higher affine power without combining its branch with the quadratic
power. Its moving divisor `e(m+2p+1)` is nonzero at resonance when `e`
is nonzero, while the stationary chart needs no order divisor at all.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample
open AffineQuadraticOrderLowering
open AffineQuadraticReciprocals (v i add mul)

private def witness {K : Type} [Ring K] (s : String) : K :=
  if s = "b" then 2 else if s = "m" then -4 else 1

private theorem near_real : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 + t ∧ 0 < 1 + 2*t + t^2 := by
  have hL : ContinuousAt (fun t : ℝ => 1 + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℝ => 1 + 2*t + t^2) 0 := by fun_prop
  exact (hL.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem near_complex : ∀ᶠ t : ℂ in 𝓝 0,
    1 + t ∈ Complex.slitPlane ∧ 1 + 2*t + t^2 ∈ Complex.slitPlane := by
  have hL : ContinuousAt (fun t : ℂ => 1 + t) 0 := by fun_prop
  have hQ : ContinuousAt (fun t : ℂ => 1 + 2*t + t^2) 0 := by fun_prop
  exact (hL.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num))).and
    (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num)))

local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, PowerExtension.complexWithHeads,
    PowerExtension.complex, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update,
    Real.rpow_natCast, Complex.cpow_natCast, Real.rpow_intCast, Complex.cpow_intCast, Real.rpow_neg_one,
    Complex.cpow_neg_one, one_div, assignmentWithIntegralValues] $loc)

/-- Keep the written equations and the displayed result, without added guards. -/
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.id ++ "AsWritten"
    conditions := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm.conditions.take 4 }

/-- Lower the quadratic order, without ignoring the branches of the input powers. -/
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder : CalculusRule :=
  lowerRule rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

/-- Pull out the affine power when its slope is zero. -/
def rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine : CalculusRule :=
  stationaryRule rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_real :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .real :=
  lower_sound InterpretationLaws.real true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_real :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .real :=
  stationary_sound InterpretationLaws.real true

/-- At `x = 0`, let `b = 2`, `m = -4`, and all other parameters be one.
    The source has a value near zero but the written divisor `m+2p+2` vanishes. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .real := by
  let r := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℝ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℝ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_real] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := hl.ne'
    have hQn := hq.ne'
    read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder_holds_complex :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| lower_sound InterpretationLaws.complex true

theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine_holds_complex :
    rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAtStationaryAffine.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| stationary_sound InterpretationLaws.complex true

/-- At `x = 0`, let `b = 2`, `m = -4`, and all other parameters be one.
    The source has a value near zero but the written divisor `m+2p+2` vanishes. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten.HoldsForAllExponents .complex := by
  let r := rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
  let env : String → ℂ := witness
  refine not_holdsOnDomain_of_closed_form_undefined (r := r) rfl env (0 : ℂ) ?_ ?_ ?_
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢
  · filter_upwards [near_complex] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := Complex.slitPlane_ne_zero hl
    have hQn := Complex.slitPlane_ne_zero hq
    read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness, hl, hq, hLn, hQn] at ⊢
  · read_chart [r, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten, rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, env, witness] at ⊢


local notation "written37" => rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten
local notation "base37" => rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm
local notation "lower37" => rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder

private theorem covers37 {𝕜 : Type} [NontriviallyNormedField 𝕜] {S : CoverageReading 𝕜}
    (e₀ : ∀ env, S.condition env (.ne (.var "e") (.int 0)) → env "e" ≠ 0)
    (ord₀ : ∀ env, env "m" + 2 * env "p" + 2 ≠ 0 →
      S.condition env (.ne (add (add (v "m") (mul (i 2) (v "p"))) (i 2)) (i 0)))
    (ord₁ : ∀ env, env "e" * (env "m" + 2 * env "p" + 1) ≠ 0 → S.condition env regularTest)
    (hCuts : S.cuts base37 = [] ∧ S.cuts lower37 = [])
    (hBase : S.defined base37 = S.defined written37)
    (hD : ∀ ρ, S.defined written37 ρ (written37).body → S.defined lower37 ρ (written37).body) :
    S.CoversAt written37 [base37, lower37] := by
  intro env t ht
  by_cases ho : env "m" + 2 * env "p" + 2 = 0
  · have he := e₀ env (ht.1 _ (by simp [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
      rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm]))
    have ho' : env "m" + 2 * env "p" + 1 ≠ 0 := by
      intro hz
      have hh : (1 : 𝕜) = 0 := by linear_combination ho - hz
      exact one_ne_zero hh
    refine ⟨lower37, by simp, ?_, ?_⟩
    · intro g hg
      have hg' : g = regularTest := List.mem_singleton.1 hg
      subst g
      exact ord₁ env (mul_ne_zero he ho')
    · simp only [hCuts.2]
      change ∀ᶠ v in 𝓝 t, S.defined lower37 (Function.update env "x" v) (written37).body
      exact ht.2.mono fun _ hv => hD _ hv
  · refine ⟨base37, by simp, ?_, ?_⟩
    · intro g hg
      have hg' : g ∈ (written37).conditions ∨ g = .ne (add (add (v "m") (mul (i 2) (v "p"))) (i 2)) (i 0) := by
        have hs : (base37).conditions = (written37).conditions ++
            [.ne (add (add (v "m") (mul (i 2) (v "p"))) (i 2)) (i 0)] := rfl
        rwa [hs, List.mem_append, List.mem_singleton] at hg
      rcases hg' with hh | rfl
      · exact ht.1 g hh
      · exact ord₀ env ho
    · simp only [hCuts.1]
      change ∀ᶠ v in 𝓝 t, S.defined base37 (Function.update env "x" v) (written37).body
      rw [hBase]
      exact ht.2

/-- The printed rule works away from its order pole. The lowering recurrence covers the pole. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants written37 [] [base37, lower37] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
      rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness] at ⊢
  · filter_upwards [near_real] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := hl.ne'
    have hQn := hq.ne'
    read_chart [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
      rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm,
      witness, hl, hq, hLn, hQn] at ⊢
  · intro E _
    refine covers37 (fun _ h => ?_) (fun _ h => ?_) (fun _ h => ?_) ⟨rfl, rfl⟩ rfl (fun _ h => h)
    · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h
    all_goals simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      regularTest, divisor, order, add, mul, v, i] using h

/-- The same split covers every written complex source point off the principal cuts. -/
theorem rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written37 [] [base37, lower37] .complex := by
  refine ⟨by simp, ?_, ⟨.none, witness, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
      rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm, witness] at ⊢
  · filter_upwards [near_complex] with t ht
    obtain ⟨hl, hq⟩ := ht
    have hLn := Complex.slitPlane_ne_zero hl
    have hQn := Complex.slitPlane_ne_zero hq
    read_chart [rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
      rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm,
      witness, hl, hq, hLn, hQn] at ⊢
  · intro E _
    refine covers37 (fun _ h => ?_) (fun _ h => ?_) (fun _ h => ?_) ⟨rfl, rfl⟩ rfl ?_
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] using h
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        regularTest, divisor, order, add, mul, v, i] using h
    · simpa [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers,
        regularTest, divisor, order, add, mul, v, i] using h
    · intro ρ h
      simpa [CoverageReading.complex, HasValueOffCuts, Expr.variesWith, Expr.varList,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, lowerRule,
        rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormAsWritten,
        rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedFormByLoweringQuadraticOrder,
        rubi01_02_01_03Rule037LinearPowerTimesLinearTimesQuadraticPowerClosedForm] using h

end OSR.Rubi

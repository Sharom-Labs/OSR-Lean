module


public import OSR.Rubi.Chapter01.Section01_01_03_05.ProofsAffineThreeBinomialExpansionsWithoutOrderSelectors
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.UndefinedWrittenResult

/-! # The integer-order factor when two binomials are proportional -/

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem proportional_integer_power_merge {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {A B C q : 𝕜} (k : ℤ) (h : A = C * B) (hB : P.powDefined B q) :
    P.powDefined B (q + k) ∧
      P.pow A (k : 𝕜) * P.pow B q = C ^ k * P.pow B (q + k) := by
  refine ⟨K.defined_add_int k hB, ?_⟩
  rw [h, K.pow_int, mul_zpow, K.pow_add_int _ _ _ (K.ne_zero _ _ hB)]
  ring

/-- Keep exactly the written negative integer first order and the upper bound on the second order. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten : CalculusRule :=
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansion with
    id := rubi01_01_03_05Rule012ThreeBinomialPowersExpansion.id ++ "AsWritten"
    conditions := rubi01_01_03_05Rule012ThreeBinomialPowersExpansion.conditions.take 3 }

/-- Combine the first order into the second base. Only the integer order is
used on the scale, so its sign or principal argument is unrestricted. -/
def rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase : CalculusRule :=
  let binomial (a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.pow (.var "x") (.var "n")))
  { rubi01_01_03_05Rule012ThreeBinomialPowersExpansion with
    id := rubi01_01_03_05Rule012ThreeBinomialPowersExpansion.id ++ "OnSecondBase"
    conditions := [.eq (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d")),
      .ne (.var "b") (.int 0), .int (.var "p")]
    result := .app2 .mul (.pow (.app2 .div (.var "b") (.var "d")) (.var "p")) (.var "I1")
    integrals := [("I1", .app2 .mul (.pow (binomial "c" "d") (.app2 .add (.var "q") (.var "p")))
      (.pow (binomial "e" "f") (.var "r")))] }

private theorem expansion_on_second_base {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    let R := rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase
    ReductionHoldsForAllExponents I P "x" R.conditions R.body R.result R.integrals := by
  intro R env hcs t hF
  simp [R, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨hdet, hb, k, hk⟩ := hcs
  have hk' := (I.toInt?_eq _ _).1 hk
  subst p
  obtain ⟨⟨⟨hN, _⟩, -, hB⟩, -, hE⟩ := hF
  have hd : d ≠ 0 := by
    rintro rfl
    have hc : c = 0 := (mul_eq_zero.mp (by simpa using hdet)).resolve_left hb
    exact L.pow.ne_zero _ _ hB.self_of_nhds (by simp [hc])
  have hrel (w : 𝕜) : a + b * w = (b / d) * (c + d * w) := by
    field_simp [hd]
    linear_combination -hdet
  have hshift := hB.mono fun v hv => L.pow.defined_add_int k hv
  refine ⟨by tauto, fun Φ hΦ => ⟨⟨hd, ?_⟩, ?_⟩⟩
  · exact (L.pow_eq_of_zpow_eq k (div_ne_zero hb hd) rfl rfl).1
  · convert hΦ.const_mul (P.pow (b / d) (k : 𝕜)) using 1
    rw [(proportional_integer_power_merge L.pow k (hrel _) hB.self_of_nhds).2, L.pow.pow_int]
    ring

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase_holds_real :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase.HoldsForAllExponents .real :=
  expansion_on_second_base InterpretationLaws.real

theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase_holds_complex :
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (expansion_on_second_base InterpretationLaws.complex)

private theorem power_sample_real : ∀ᶠ v : ℝ in 𝓝 1, 0 < 1 + v :=
  (show Continuous (fun v : ℝ => 1 + v) by fun_prop).continuousAt.eventually
    (lt_mem_nhds (by norm_num))

private theorem power_sample_complex : ∀ᶠ v : ℂ in 𝓝 1, 1 + v ∈ Complex.slitPlane :=
  (show Continuous (fun v : ℂ => 1 + v) by fun_prop).continuousAt.eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))

local macro "readPowerComplex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
    Function.update, evalWithPowers, FieldInterpretation.complex, ComplexFunctions.sqrt, Complex.cpow_neg,
    intValue?_eq_some_iff, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
    CalculusRule.residualIntegralHoles, PrincipalDomain.complex, PowerExtension.complex,
    PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation, assignmentWithIntegralValues,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten, rubi01_01_03_05Rule012ThreeBinomialPowersExpansion])

private def powerWitness {𝕜 : Type} [One 𝕜] [Neg 𝕜] (s : String) : 𝕜 :=
  if s = "p" || s = "q" then -1 else 1

local macro "readPowerReal" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [$ts,*, CoverageReading.real, PowerExtension.realWithHeads,
    FieldInterpretation.withHeadInterpretation, powerWitness,
    rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten, rubi01_01_03_05Rule012ThreeBinomialPowersExpansion])

/-- All three bases are `1+x`, with first and second orders `-1`.
The input is regular near `1`, but the printed coefficient divides by zero. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten_not_holds_real :
    ¬ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten.HoldsForAllExponents .real := by
  let R := rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := R) rfl ?_ powerWitness (1 : ℝ) ?_ ?_ ?_
  · intro i hi
    simp [R, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten, rubi01_01_03_05Rule012ThreeBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · readPowerReal [R, powerWitness, FieldInterpretation.real]
  · filter_upwards [power_sample_real, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    readPowerReal [R, hv, hx, hv.ne']
  · intro Φ
    readPowerReal [R, powerWitness, FieldInterpretation.real, PowerExtension.real]

/-- The constant, distinct-factor and proportional charts cover the printed source. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten []
      [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors,
        rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors,
        rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase] .real := by
  refine ⟨by simp, ?_, ⟨.none, powerWitness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readPowerReal [powerWitness, FieldInterpretation.real]
  · filter_upwards [power_sample_real, lt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with v hv hx
    readPowerReal [hv, hx, hv.ne']
  · intro E _ env t h
    by_cases hb : env "b" = 0
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors, by simp, ?_, h.2⟩
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb]
    by_cases hd : env "b" * env "c" = env "a" * env "d"
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase, by simp, ?_, h.2⟩
      have hp := h.1 _ List.mem_cons_self
      simpa [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb, hd] using hp
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, by simp, ?_, h.2⟩
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers]
      exact fun h0 => hd (by linear_combination h0)

/-- All three bases are `1+x`, with first and second orders `-1`.
The input is regular near `1`, but the printed coefficient divides by zero. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten_not_holds_complex :
    ¬ rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten.HoldsForAllExponents .complex := by
  let R := rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten
  refine not_holdsOnDomain_of_reduction_result_undefined (r := R) rfl ?_ powerWitness (1 : ℂ) ?_ ?_ ?_
  · intro i hi
    simp [R, rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten, rubi01_01_03_05Rule012ThreeBinomialPowersExpansion] at hi
    rcases hi with rfl | rfl <;> rfl
  · readPowerComplex [R, powerWitness, FieldInterpretation.complex]
  · filter_upwards [power_sample_complex, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    readPowerComplex [R, powerWitness, hv, hx, Complex.slitPlane_ne_zero hv]
  · intro Φ
    readPowerComplex [R, powerWitness, FieldInterpretation.complex, PowerExtension.complex]

/-- The constant, distinct-factor and proportional charts cover the printed source. -/
theorem rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_01_03_05Rule012ThreeBinomialPowersExpansionAsWritten []
      [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors,
        rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors,
        rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase] .complex := by
  refine ⟨by simp, ?_, ⟨.none, powerWitness, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro R (rfl | rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · readPowerComplex [powerWitness, FieldInterpretation.complex]
  · filter_upwards [power_sample_complex, Complex.isOpen_slitPlane.mem_nhds (by simp : (1 : ℂ) ∈ Complex.slitPlane)] with v hv hx
    readPowerComplex [powerWitness, hv, hx, Complex.slitPlane_ne_zero hv]
  · intro E _ env t h
    by_cases hb : env "b" = 0
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors, by simp, ?_, h.2⟩
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionConstantCaseWithoutOrderSelectors, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hb]
    by_cases hd : env "b" * env "c" = env "a" * env "d"
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase, by simp, ?_, h.2⟩
      have hp := h.1 _ List.mem_cons_self
      simpa [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionOnSecondBase, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, hb, hd] using hp
    · refine ⟨rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, by simp, ?_, h.2⟩
      simp [rubi01_01_03_05Rule012ThreeBinomialPowersExpansionNondegenerateWithoutOrderSelectors, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers]
      exact fun h0 => hd (by linear_combination h0)

end OSR.Rubi

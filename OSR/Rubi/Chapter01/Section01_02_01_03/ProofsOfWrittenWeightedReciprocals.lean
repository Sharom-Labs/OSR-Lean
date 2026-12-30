module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsCommonRootPowerReduction
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult
import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Independent divisor failures in the weighted common-root recurrence -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open OSR.FractionalPower.RealCounterexample

/-- Use the literal recurrence with the written negative integer orders and no added divisor guards. -/
def rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.id ++ "AsWritten"
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .int (.var "m"), .gt (.int 0) (.var "m"), .int (.var "n"), .gt (.int 0) (.var "n"),
      .eq (.app2 .add (.var "m") (.var "p")) (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
      .ne (.var "e") (.int 0), .ne (.var "b") (.int 0), .ne (.var "c") (.int 0), .ne (.var "p") (.int 0)] }

private def rootSample {K : Type} [Field K] (shared : Bool) (s : String) : K :=
  if s = "m" ∨ s = "n" then -1 else if s = "p" then -(1/2)
  else if s = "a" ∨ s = "d" then (if shared then 1 else 0)
  else if s = "b" then (if shared then 2 else 1) else 1

local macro "read_common_root_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| real_defined [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction, rootSample,
    CoverageReading.real, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation,
    PowerExtension.real, FieldInterpretation.real, intValue?_eq_some_iff, Function.update, List.head!, $ts,*])

local macro "read_common_root_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| complex_defined [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction, rootSample,
    CoverageReading.complex, PowerExtension.complexWithHeads, FieldInterpretation.withHeadInterpretation,
    Complex.cpow_two, $ts,*])

private theorem real_root_bases_near_one (d b : ℝ) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    ∀ᶠ t : ℝ in 𝓝 1, 0 < t ∧ 0 < d+t ∧ 0 < d+b*t+t^2 := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
  have ht' : 0 < t := ht
  exact ⟨ht', by positivity, by positivity⟩

private theorem complex_root_bases_near_one (d b : ℂ) (hd : d+1 ∈ Complex.slitPlane)
    (hq : d+b+1 ∈ Complex.slitPlane) :
    ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane ∧ d+t ∈ Complex.slitPlane ∧ d+b*t+t^2 ∈ Complex.slitPlane := by
  have h₁ := (show ContinuousAt (fun t : ℂ => d+t) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds hd)
  have h₂ := (show ContinuousAt (fun t : ℂ => d+b*t+t^2) 1 by fun_prop).eventually_mem
    (Complex.isOpen_slitPlane.mem_nhds (by simpa using hq))
  exact (show ∀ᶠ t : ℂ in 𝓝 1, t ∈ Complex.slitPlane from Complex.isOpen_slitPlane.mem_nhds (by simp)).and (h₁.and h₂)

/-- The common root is repeated, so `be−2cd` is zero. The original source is regular near `1`. -/
theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_real :
    ¬ rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten) rfl ?_
    (rootSample true : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · read_common_root_real []
  · filter_upwards [real_root_bases_near_one 1 2 (by norm_num) (by norm_num)] with t ⟨ht, hl, hq⟩
    read_common_root_real [ht, hl, hq, ht.ne', hl.ne', hq.ne']
  · intro Φ
    read_common_root_real []

/-- The common root is zero, so the negative power of `-d` is undefined. The original source is regular near `1`. -/
theorem weighted_reciprocal_at_zero_intercept_not_holds_real :
    ¬ rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten) rfl ?_
    (rootSample false : String → ℝ) 1 ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · read_common_root_real []
  · filter_upwards [real_root_bases_near_one 0 1 (by norm_num) (by norm_num)] with t ⟨ht, hl, hq⟩
    read_common_root_real [ht, hl, hq, ht.ne', hl.ne', hq.ne']
  · intro Φ
    read_common_root_real []

/-- The common root is repeated, so `be−2cd` is zero. The original source is regular near `1`. -/
theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten) rfl ?_
    (rootSample true : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · read_common_root_complex []
  · filter_upwards [complex_root_bases_near_one 1 2 (by norm_num [Complex.mem_slitPlane_iff])
      (by norm_num [Complex.mem_slitPlane_iff])] with t ⟨ht, hl, hq⟩
    read_common_root_complex [ht, hl, hq, Complex.slitPlane_ne_zero ht,
      Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq]
  · intro Φ
    read_common_root_complex []

/-- The common root is zero, so the negative power of `-d` is undefined. The original source is regular near `1`. -/
theorem weighted_reciprocal_at_zero_intercept_not_holds_complex :
    ¬ rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_reduction_result_undefined (r := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten) rfl ?_
    (rootSample false : String → ℂ) 1 ?_ ?_ ?_
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    rfl
  · read_common_root_complex []
  · filter_upwards [complex_root_bases_near_one 0 1 (by norm_num [Complex.mem_slitPlane_iff])
      (by norm_num [Complex.mem_slitPlane_iff])] with t ⟨ht, hl, hq⟩
    norm_num at hl hq
    read_common_root_complex [ht, hl, hq, Complex.slitPlane_ne_zero ht,
      Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq]
  · intro Φ
    read_common_root_complex []

open CommonRootPower (weight reciprocal quad first rootQuad second normFactor order common_root_reciprocal_value)

/-- Lower the quadratic to an inverse square root while keeping the cofactor as an integral power. -/
def rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal : CalculusRule :=
  { rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten with
    id := rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction.id ++ "ByCofactorReciprocal"
    result := .var "I1"
    integrals := [("I1", .app2 .mul weight reciprocal)] }

set_option linter.unusedSimpArgs false in
private theorem weighted_reciprocal_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.conditions
      rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.body rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.result rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal, rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten, rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReduction,
    weight, reciprocal, first, quad, rootQuad, second, normFactor, order] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [assignmentWithIntegrals, String.reduceEq, ite_true,
    weight, reciprocal, first, quad, rootQuad, second, normFactor, order]
  read_rule
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "n" = n, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨ha, ⟨j, rfl⟩, _, _, _, hp, he, _⟩ := hc
  obtain ⟨⟨hn, hm⟩, hq⟩ := hF
  let U := d+e*x
  let Q := a+b*x+c*x^2
  let T := (b*e + -1*c*d + c*e*x)*(e^2)⁻¹
  have hU : U ≠ 0 := L.pow.ne_zero _ _ hm
  have he2 := pow_ne_zero 2 he
  have hQ : Q ≠ 0 := L.pow.ne_zero _ _ hq
  have hprod : Q = U*T := by
    dsimp [Q, U, T]
    field_simp
    linear_combination ha
  have hT : T ≠ 0 := fun h => hQ (by rw [hprod, h, mul_zero])
  obtain ⟨hr, hval⟩ := common_root_reciprocal_value L hprod hU hT hq hp
  rw [show -1 * (j : 𝕜) + -1 = ((-j-1 : ℤ) : 𝕜) by push_cast; ring]
  refine ⟨⟨⟨hn, he2, L.pow.int_defined _ _ hT⟩, hr, mul_ne_zero hU (L.root_ne_zero hr hQ)⟩, ?_⟩
  change True ∧ P.pow x n * P.pow T _ * (U * I.root Q 2)⁻¹ = P.pow x n * P.pow U j * P.pow Q p
  exact ⟨trivial, by rw [mul_assoc (P.pow x n) (P.pow U j), hval, L.pow.pow_int, mul_assoc]⟩

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal_holds_real :
    rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.HoldsForAllExponents .real :=
  weighted_reciprocal_holds InterpretationLaws.real

/-- Source selectors and powered bases are unchanged by the cofactor reduction. -/
theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal] .real := by
  refine ⟨by simp, ?_, ⟨.none, rootSample true, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_common_root_real []
  · filter_upwards [real_root_bases_near_one 1 2 (by norm_num) (by norm_num)] with t ⟨ht, hl, hq⟩
    read_common_root_real [ht, hl, hq, ht.ne', hl.ne', hq.ne']
  · intro E _ env x h
    exact ⟨rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal, by simp, h.1, h.2⟩

theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal_holds_complex :
    rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal.HoldsForAllExponents .complex :=
  .of_off_all_cuts rfl (weighted_reciprocal_holds InterpretationLaws.complex)

/-- Source selectors and powered bases are unchanged by the cofactor reduction. -/
theorem rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionAsWritten [] [rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal] .complex := by
  refine ⟨by simp, ?_, ⟨.none, rootSample true, 1, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro r rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_common_root_complex []
  · filter_upwards [complex_root_bases_near_one 1 2 (by norm_num [Complex.mem_slitPlane_iff])
      (by norm_num [Complex.mem_slitPlane_iff])] with t ⟨ht, hl, hq⟩
    read_common_root_complex [ht, hl, hq, Complex.slitPlane_ne_zero ht,
      Complex.slitPlane_ne_zero hl, Complex.slitPlane_ne_zero hq]
  · intro E _ env x h
    exact ⟨rubi01_02_01_03Rule034XPowerTimesLinearPowerTimesQuadraticPowerReductionByCofactorReciprocal, by simp, h.1, h.2⟩

end OSR.Rubi

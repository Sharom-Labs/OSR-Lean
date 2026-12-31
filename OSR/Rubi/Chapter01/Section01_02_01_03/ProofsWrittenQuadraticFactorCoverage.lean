module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsQuadraticReleaseFactorSplit
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsRule066TwoLinearPowersTimesQuadraticPowerRewriting
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Retain the written result and make the matched affine slope explicit. -/
def rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten : CalculusRule :=
  { rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting with
    id := "integration.rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten"
    conditions := rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting.conditions ++
      [.ne (.var "e") (.int 0)] }

local notation "written" => rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten
local notation "ordinary" => rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate
local notation "factor" => rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex
local notation "grouped" => rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower

private theorem quadratic066_source :
    ∃ (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ), E.Admits HeadSemantics.complex [] ∧
      (CoverageReading.complex E).SourceAt written env t := by
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "b" ∨ s = "g" then 0 else 1
  refine ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩
  · norm_num [env, CoverageReading.complex, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,
      HasValueOffCuts, ConditionHoldsWithPrincipalValues, evalWithPowers, Expr.closed, PrincipalDomain.complex,
      Complex.cpow_natCast, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff]
  · have ha : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
      ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => 1 + v))).mem_nhds
        (by norm_num [Complex.mem_slitPlane_iff]))
    have hb : ∀ᶠ v : ℂ in 𝓝 0, 1 - v ^ 2 ∈ Complex.slitPlane :=
      ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => 1 - v ^ 2))).mem_nhds
        (by norm_num [Complex.mem_slitPlane_iff]))
    filter_upwards [ha, hb] with v ha hb
    norm_num [env, CoverageReading.complex, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,
      HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
      PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Function.update, ha,
      sub_eq_add_neg]

    exact Or.inl (by simpa only [sub_eq_add_neg] using hb)

private theorem quadratic066_grouped (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (h : (CoverageReading.complex E).SourceAt written env t) :
    (CoverageReading.complex E).AppliesAt grouped env t := by
  refine ⟨?_, h.2⟩
  have hq := (h.1 _ List.mem_cons_self).2.2
  have hd := (h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).2.2.2.2
  have hc := (h.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).2.2.2.2
  have he : env "e" ≠ 0 := by
    intro he
    have hd0 : env "d" ≠ 0 := by intro hz; simp [evalWithPowers, hz] at hd
    have hc0 : env "c" ≠ 0 := by intro hz; simp [evalWithPowers, hz] at hc
    exact mul_ne_zero hc0 (pow_ne_zero 2 hd0) (by
      simpa [evalWithPowers, he, Complex.cpow_natCast, PowerExtension.complexWithHeads,
        PowerExtension.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] using hq)
  intro g hg
  have hg' : g = (written).conditions.head! ∨ g = .ne (.var "e") (.int 0) := by
    simpa [rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithGroupedQuadraticPower,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, affineRootConditions] using hg
  rcases hg' with rfl | rfl
  · exact h.1 _ List.mem_cons_self
  · exact ⟨trivial, trivial, by simpa [evalWithPowers] using he⟩

/-- The written sign tests and the resultant force a nonzero slope; the grouped result keeps the original power chart. -/
theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [ordinary, grouped] .complex := by
  refine ⟨by simp, ?_, quadratic066_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨grouped, by simp, quadratic066_grouped E env t h⟩

theorem quadratic066_factor_or_grouped_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written [] [factor, grouped] .complex := by
  refine ⟨by simp, ?_, quadratic066_source, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · intro E _ env t h
    exact ⟨grouped, by simp, quadratic066_grouped E env t h⟩

private noncomputable def cutWitness (s : String) : ℂ :=
  if s = "c" then -1 else if s = "b" then 2 * Complex.I else if s = "e" then Complex.I
  else if s = "p" then 1 / 2 else if s = "g" then 0 else 1

local macro "read_cut_witness" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [cutWitness, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
    rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting, HasValueOffCuts,
    ConditionHoldsWithPrincipalValues, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    Function.update, List.head!, $ts,*])

/-- At `x = 2i`, the source's negative affine base has integer order.
The written split instead raises a negative varying base to a half order. -/
theorem rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten_not_holds_complex :
    ¬ rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten.HoldsForAllExponents .complex := by
  let t := 2 * Complex.I
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := written) rfl cutWitness t ?_ ?_
    (written).integrals.head! (by read_cut_witness []) ?_
  · read_cut_witness [mul_assoc, Complex.I_sq, Complex.mem_slitPlane_iff]
  · have hl : ∀ᶠ v in 𝓝 t, 1 + Complex.I * v ≠ 0 :=
      (show ContinuousAt (fun v : ℂ => 1 + Complex.I * v) t by fun_prop).eventually_ne
        (by simp [t, mul_left_comm, ← mul_assoc, Complex.I_sq]; ring_nf; norm_num [Complex.I_sq])
    have hq : ∀ᶠ v in 𝓝 t, 1 + (2 * Complex.I) * v + -1 * v^2 ∈ Complex.slitPlane :=
      (show ContinuousAt (fun v : ℂ => 1 + (2 * Complex.I) * v + -1 * v^2) t by fun_prop).eventually
        (Complex.isOpen_slitPlane.mem_nhds (by dsimp [t]; ring_nf; norm_num [Complex.I_sq, Complex.mem_slitPlane_iff]))
    filter_upwards [hl, hq] with v hl hq
    read_cut_witness [hl, hq]
    exact ⟨Or.inr ⟨1, by norm_num⟩, Or.inl (by simpa using hq)⟩
  · have hhalf : ¬ ∃ k : ℤ, (1 / 2 : ℂ) = k := by
      rintro ⟨k, hk⟩
      have hk' : (1 / 2 : ℝ) = (k : ℝ) := by simpa using congrArg Complex.re hk
      have h₂ : (2*k : ℤ) = 1 := by exact_mod_cast (show 2 * (k : ℝ) = 1 by linarith)
      omega
    read_cut_witness [t, Complex.I_sq, Complex.inv_I, Complex.mem_slitPlane_iff,
      intValue?_eq_some_iff, hhalf]

/-- Neither split principal power is licensed on this nonreal slope. -/
theorem quadratic066_split_cases_do_not_cover_complex :
    ¬ CalculusRule.CoveredByVariants written [] [ordinary, factor] .complex := by
  let env : String → ℂ := fun s => if s = "c" then -1 else if s = "b" then 2 * Complex.I
    else if s = "e" then Complex.I else if s = "p" then 1 / 2 else 1
  let E : HeadInterpretation ℂ := .none
  intro h
  have hs : (CoverageReading.complex E).SourceAt written env 0 := by
    refine ⟨?_, ?_⟩
    · norm_num [env, CoverageReading.complex, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,
        HasValueOffCuts, ConditionHoldsWithPrincipalValues, evalWithPowers, Expr.closed, PrincipalDomain.complex,
        Complex.cpow_natCast, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.I_sq]
      ring_nf
      simp [Complex.I_sq]
    · have ha : ∀ᶠ v : ℂ in 𝓝 0, 1 + Complex.I * v ∈ Complex.slitPlane :=
        ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => 1 + Complex.I * v))).mem_nhds
          (by norm_num [Complex.mem_slitPlane_iff]))
      have hb : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ∈ Complex.slitPlane :=
        ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => 1 + v))).mem_nhds
          (by norm_num [Complex.mem_slitPlane_iff]))
      have hc : ∀ᶠ v : ℂ in 𝓝 0, 1 + (2 * Complex.I) * v - v ^ 2 ∈ Complex.slitPlane :=
        ((Complex.isOpen_slitPlane.preimage (by fun_prop : Continuous (fun v : ℂ => 1 + (2 * Complex.I) * v - v ^ 2))).mem_nhds
          (by norm_num [Complex.mem_slitPlane_iff]))
      filter_upwards [ha, hb, hc] with v ha hb hc
      norm_num [env, CoverageReading.complex, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingAsWritten,
      rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewriting,
        HasValueOffCuts, evalWithPowers, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.varyingVariables,
        PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Function.update, ha, hb]
      exact Or.inl (by simpa only [sub_eq_add_neg] using hc)
  obtain ⟨r, hr, hr'⟩ := h.2.2.2 E (by simp [HeadInterpretation.Admits]) env 0 hs
  have hhalf : ¬ ∃ n : ℤ, (1 / 2 : ℂ) = n := by
    rintro ⟨n, hn⟩
    have hn' : (1 / 2 : ℝ) = (n : ℝ) := by simpa using congrArg Complex.re hn
    have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  let forbidden : Condition := .or (.int (.var "p")) (.gt (.pow (.var "e") (.int 2)) (.int 0))
  have hforbidden : forbidden ∈ r.conditions := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · simp [forbidden, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingNondegenerate]
    · simp [forbidden, rubi01_02_01_03Rule066TwoLinearPowersTimesQuadraticPowerRewritingWithFactorDomainComplex]
  have wrong := hr'.1 _ hforbidden
  norm_num [forbidden, CoverageReading.complex, env, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, intValue?_eq_some_iff, Expr.closed, PowerExtension.complexWithHeads,
    PowerExtension.complex, Complex.cpow_natCast, Complex.I_sq, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex] at wrong
  exact hhalf wrong

end OSR.Rubi

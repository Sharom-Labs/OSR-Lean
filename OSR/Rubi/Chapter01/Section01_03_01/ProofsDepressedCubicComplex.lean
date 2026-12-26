module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_03_01.ProofsDepressedCubicReal
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DepressedCubicFactors
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Complex charts for two depressed cubic power rules

The separate powers of the linear and quadratic factors need not have values
on the source domain for one fixed choice of phases. Give each factor its
own fixed nonzero multiplier. Independent signs already suffice to choose
a chart at any point: each factor is nonzero wherever the source is defined. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def depressedCubicChartLeft : Expr := .app2 .mul (.var "s") depressedCubicLeft

def depressedCubicChartRight : Expr := .app2 .mul (.var "q") depressedCubicRight

def depressedCubicChartPow : Expr :=
  .app2 .mul (.pow depressedCubicChartLeft (.var "p")) (.pow depressedCubicChartRight (.var "p"))

/-- Exponentiate the log difference only after multiplying by `p`; taking a
power of its exponential would discard the branch correction. -/
def depressedCubicChartPhase : Expr :=
  .app1 .exp (.app2 .mul (.var "p")
    (.app2 .sub (.app1 .ln (depressedCubicExpr (.var "x")))
      (.app2 .add (.app1 .ln depressedCubicChartLeft) (.app1 .ln depressedCubicChartRight))))

def depressedCubicChartIntegrand (w : Bool) : Expr :=
  depressedCubicWeighted w (.app2 .mul depressedCubicChartPhase depressedCubicChartPow)

def depressedCubicComplexRule (weighted : Bool) : CalculusRule :=
  let r := depressedCubicRule weighted
  { r with id := r.id ++ "ComplexRootFactors"
           result := .var "I1"
           independent := r.independent ++ ["r", "s", "q"]
           conditions := r.conditions ++ [depressedCubicRootGuard, .ne (.var "s") (.int 0), .ne (.var "q") (.int 0)]
           offCutComplex := [depressedCubicChartLeft, depressedCubicChartRight]
           integrals := [("I1", depressedCubicChartIntegrand weighted)] }

def rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors : CalculusRule := depressedCubicComplexRule false

def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors : CalculusRule := depressedCubicComplexRule true

def rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors.heads : List HeadSemantics := []

def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors.heads : List HeadSemantics := []

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E

private def cP (v : String → ℂ) (x : ℂ) : ℂ := v "a" + v "b" * x + v "d" * x ^ 3
private def cL (v : String → ℂ) (x : ℂ) : ℂ := v "s" * (x - v "r")
private def cQ (v : String → ℂ) (x : ℂ) : ℂ := v "q" * (v "b" + v "d" * (x ^ 2 + v "r" * x + v "r" ^ 2))

private theorem depressed_root_complex (E : HeadInterpretation ℂ) (v : String → ℂ) :
    ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v depressedCubicRootGuard ↔ cP v (v "r") = 0 := by
  norm_num [depressedCubicRootGuard, depressedCubicExpr, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    PowerExtension.complexWithHeads, PowerExtension.complex, intValue_complex_three, Complex.cpow_ofNat, cP]

private theorem depressed_chart_read (E : HeadInterpretation ℂ) (v : String → ℂ) (x : ℂ) :
    let u := Function.update v "x" x
    (DefinedWithPowers (𝕀 E) (𝕡 E) u depressedCubicChartLeft ∧ evalWithPowers (𝕀 E) (𝕡 E) u depressedCubicChartLeft = cL v x) ∧
    (DefinedWithPowers (𝕀 E) (𝕡 E) u depressedCubicChartRight ∧ evalWithPowers (𝕀 E) (𝕡 E) u depressedCubicChartRight = cQ v x) ∧
    (DefinedWithPowers (𝕀 E) (𝕡 E) u (depressedCubicExpr (.var "x")) ∧ evalWithPowers (𝕀 E) (𝕡 E) u (depressedCubicExpr (.var "x")) = cP v x) := by
  norm_num [depressedCubicChartLeft, depressedCubicChartRight, depressedCubicLeft, depressedCubicRight,
    depressedCubicExpr, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex, intValue_complex_two,
    intValue_complex_three, Complex.cpow_ofNat, cL, cQ, cP, ← sub_eq_add_neg]

private theorem depressed_complex_conds (E : HeadInterpretation ℂ) (v : String → ℂ) (w : Bool)
    (hc : ∀ e ∈ (depressedCubicComplexRule w).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v e) :
    cP v (v "r") = 0 ∧ v "s" ≠ 0 ∧ v "q" ≠ 0 ∧ v "d" ≠ 0 ∧ ¬ ∃ j : ℤ, v "p" = j := by
  refine ⟨(depressed_root_complex E v).mp (hc _ (List.mem_append_right _ (by simp))),
    (by simpa [evalWithPowers] using (hc (.ne (.var "s") (.int 0)) (List.mem_append_right _ (by simp))).2.2),
    (by simpa [evalWithPowers] using (hc (.ne (.var "q") (.int 0)) (List.mem_append_right _ (by simp))).2.2), ?_, ?_⟩
  · simpa [evalWithPowers] using (hc (.ne (.var "d") (.int 0)) (List.mem_append_left _ (by cases w <;> simp [depressedCubicRule,
      rubi01_03_01Rule005CubicPowerRewriting, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting]))).2.2
  · rintro ⟨j, hj⟩
    have hn := hc (.nint (.var "p")) (List.mem_append_left _ (by cases w <;> simp [depressedCubicRule,
      rubi01_03_01Rule005CubicPowerRewriting, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting]))
    exact hn.2 ⟨j, (𝕀 E).toInt?_eq _ _ |>.2 hj⟩

private theorem depressed_left_deriv (v : String → ℂ) (z : ℂ) : HasDerivAt (cL v) (v "s") z := by
  unfold cL
  simpa using ((hasDerivAt_id z).sub_const (v "r")).const_mul (v "s")

private theorem depressed_right_deriv (v : String → ℂ) (z : ℂ) :
    HasDerivAt (cQ v) (v "q" * v "d" * (2 * z + v "r")) z := by
  unfold cQ
  convert ((((((hasDerivAt_id z).pow 2).add ((hasDerivAt_id z).const_mul (v "r"))).add_const (v "r" ^ 2)).const_mul (v "d")).const_add (v "b")).const_mul (v "q") using 1
  · funext x; simp
  · simp; ring

private theorem depressed_right_varies (v : String → ℂ) (hq : v "q" ≠ 0) (hd : v "d" ≠ 0) (t : ℂ) :
    HasNonzeroDerivativeNear t (cQ v) := by
  let z₀ := -v "r" / 2
  have hn : ∀ᶠ z in 𝓝[≠] t, z ≠ z₀ := by
    rcases eq_or_ne t z₀ with rfl | h
    · exact self_mem_nhdsWithin
    · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds h)
  refine ⟨_, hn.mono fun z hz => ⟨depressed_right_deriv v z, mul_ne_zero (mul_ne_zero hq hd) ?_⟩⟩
  intro he
  apply hz
  unfold z₀
  rw [eq_div_iff two_ne_zero]
  linear_combination he

/-- The correction multiplying the split powers is locally constant on each chart. -/
private theorem depressed_chart_deriv (E : HeadInterpretation ℂ) (v : String → ℂ) (z : ℂ)
    (hr : cP v (v "r") = 0) (hs : v "s" ≠ 0) (hq : v "q" ≠ 0)
    (hP : cP v z ∈ Complex.slitPlane) (hL : cL v z ∈ Complex.slitPlane) (hQ : cQ v z ∈ Complex.slitPlane) :
    HasDerivAt (fun x => cP v x ^ v "p" / (cL v x ^ v "p" * cQ v x ^ v "p")) 0 z := by
  let γ := (v "s" * v "q")⁻¹
  have he (x : ℂ) : cP v x = γ * cL v x * cQ v x := by
    have hf := depressed_cubic_factor hr x
    unfold γ cL cQ cP
    field_simp
    linear_combination -hf
  let K := InterpretationLaws.complexWithHeads E
  have hA := HasLogarithmicDerivativeAt.of_deriv (depressed_left_deriv v z) (Complex.slitPlane_ne_zero hL)
  have hB := HasLogarithmicDerivativeAt.of_deriv (depressed_right_deriv v z) (Complex.slitPlane_ne_zero hQ)
  have hd := ((HasLogarithmicDerivativeAt.const (inv_ne_zero (mul_ne_zero hs hq)) z).mul hA).mul hB
  change HasLogarithmicDerivativeAt (fun x => γ * cL v x * cQ v x) _ z at hd
  have hp := (hd.congr (.of_forall he)).pow K (p := v "p") (.inl hP)
  have hden := ((hA.pow K (p := v "p") (.inl hL)).mul (hB.pow K (p := v "p") (.inl hQ))).inv
  simpa only [div_eq_mul_inv, PowerExtension.complexWithHeads, PowerExtension.complex] using ((hp.mul hden).hasDerivAt_zero (by ring))

private theorem depressed_cubic_source_complex (E : HeadInterpretation ℂ) (v : String → ℂ) (x : ℂ) (w : Bool)
    (hn : ¬ ∃ j : ℤ, v "p" = j)
    (hf : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x) (depressedCubicRule w).body) :
    cP v x ∈ Complex.slitPlane := by
  have h3 : ∃ n : ℤ, (3 : ℂ) = n ∧ (n < 0 → x ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  have hp : cP v x ∈ Complex.slitPlane ∨ cP v x ≠ 0 ∧ ∃ j : ℤ, v "p" = j := by
    cases w <;> simp [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
      rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
      PowerExtension.complex, Complex.cpow_ofNat, intValue_complex_three, h3, cP] at hf ⊢
    all_goals first | exact hf | exact hf.2
  exact hp.resolve_right fun h => hn h.2

private theorem depressed_chart_thin (E : HeadInterpretation ℂ) (w : Bool) :
    BranchCutsAreThin (𝕀 E) (𝕡 E) "x" (depressedCubicComplexRule w).conditions
      (depressedCubicRule w).body [depressedCubicChartLeft, depressedCubicChartRight] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun v hc t _ e he => ?_
  obtain ⟨_, hs, hq, hd, _⟩ := depressed_complex_conds E v w hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨.of_forall fun x => (depressed_chart_read E v x).1.1, ?_⟩
    refine ⟨fun _ => v "s", .of_forall fun x => ⟨?_, hs⟩⟩
    simpa only [(depressed_chart_read E v _).1.2] using depressed_left_deriv v x
  · refine ⟨.of_forall fun x => (depressed_chart_read E v x).2.1.1, ?_⟩
    exact (depressed_right_varies v hq hd t).congr fun x => (depressed_chart_read E v x).2.1.2

private theorem depressed_chart_read_integrand (E : HeadInterpretation ℂ) (v : String → ℂ) (w : Bool)
    (hn : ¬ ∃ j : ℤ, v "p" = j) (t : ℂ)
    (ht : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t)
      (undefinedOnBranchCutsOf (depressedCubicRule w).body [depressedCubicChartLeft, depressedCubicChartRight])) :
    let u := Function.update v "x" t
    DefinedWithPowers (𝕀 E) (𝕡 E) u (depressedCubicChartIntegrand w) ∧
      evalWithPowers (𝕀 E) (𝕡 E) u (depressedCubicChartIntegrand w) =
        evalWithPowers (𝕀 E) (𝕡 E) u (undefinedOnBranchCutsOf (depressedCubicRule w).body
          [depressedCubicChartLeft, depressedCubicChartRight]) := by
  have ht' := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ht
  have hP := depressed_cubic_source_complex E v t w hn ht'.1
  have hL := (depressed_chart_read E v t).1.2 ▸ (ht'.2 _ (by simp)).2
  have hQ := (depressed_chart_read E v t).2.1.2 ▸ (ht'.2 _ (by simp)).2
  have aa := depressed_chart_read E v t
  have hpow : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t) depressedCubicChartPow := by
    refine ⟨⟨aa.1.1, trivial, ?_⟩, aa.2.1.1, trivial, ?_⟩ <;> simp only [aa.1.2, aa.2.1.2]
    · exact .inr (.inl hL)
    · exact .inr (.inl hQ)
  have hphase : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t) depressedCubicChartPhase := by
    refine ⟨trivial, ⟨aa.2.2.1, ?_⟩, ⟨aa.1.1, ?_⟩, aa.2.1.1, ?_⟩
    · exact aa.2.2.2.symm ▸ Complex.slitPlane_ne_zero hP
    · exact aa.1.2.symm ▸ Complex.slitPlane_ne_zero hL
    · exact aa.2.1.2.symm ▸ Complex.slitPlane_ne_zero hQ
  have hv : evalWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" t)
        (.app2 .mul depressedCubicChartPhase depressedCubicChartPow) = cP v t ^ v "p" := by
    simp only [depressedCubicChartPhase, depressedCubicChartPow, evalWithPowers, aa.1.2, aa.2.1.2, aa.2.2.2,
      Function.update_of_ne (by decide : "p" ≠ "x")]
    change Complex.exp (v "p" * (Complex.log (cP v t) - (Complex.log (cL v t) + Complex.log (cQ v t)))) *
      (cL v t ^ v "p" * cQ v t ^ v "p") = _
    rw [Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hP),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hL),
      Complex.cpow_def_of_ne_zero (Complex.slitPlane_ne_zero hQ), ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    ring
  let u := Function.update v "x" t
  let H := Expr.app2 .mul depressedCubicChartPhase depressedCubicChartPow
  let F := Expr.pow (depressedCubicExpr (.var "x")) (.var "p")
  have he : evalWithPowers (𝕀 E) (𝕡 E) u H = evalWithPowers (𝕀 E) (𝕡 E) u F := by
    change _ = (𝕡 E).pow (evalWithPowers (𝕀 E) (𝕡 E) u (depressedCubicExpr (.var "x"))) (u "p")
    rw [aa.2.2.2]
    exact hv
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  cases w
  · exact ⟨⟨hphase, hpow⟩, he⟩
  · refine ⟨⟨ht'.1.1, hphase, hpow⟩, ?_⟩
    let W := Expr.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")
    change evalWithPowers (𝕀 E) (𝕡 E) u W * evalWithPowers (𝕀 E) (𝕡 E) u H =
      evalWithPowers (𝕀 E) (𝕡 E) u W * evalWithPowers (𝕀 E) (𝕡 E) u F
    rw [he]

private theorem depressed_chart_holds (E : HeadInterpretation ℂ) (w : Bool) :
    ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (depressedCubicComplexRule w).conditions
      (undefinedOnBranchCutsOf (depressedCubicRule w).body [depressedCubicChartLeft, depressedCubicChartRight])
      (.var "I1") [("I1", depressedCubicChartIntegrand w)] := by
  intro v hc t ht
  obtain ⟨_, _, _, _, hn⟩ := depressed_complex_conds E v w hc
  have h := ht.mono fun z => depressed_chart_read_integrand E v w hn z
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun _ => trivial, ?_⟩⟩
  · rcases List.mem_singleton.1 hi with rfl
    exact h.mono fun _ hx => hx.1
  · have H := hΦ ("I1", depressedCubicChartIntegrand w) (List.mem_cons_self ..)
    rw [h.self_of_nhds.2] at H
    simpa [assignmentWithIntegralValues, evalWithPowers] using H

private theorem depressed_holds_complex (w : Bool) : (depressedCubicComplexRule w).HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  cases w <;> exact ⟨depressed_chart_thin E _, depressed_chart_holds E _⟩

theorem rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors_holds_complex :
    rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors.heads .complex := depressed_holds_complex false

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors_holds_complex :
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors.HoldsForAllExponentsWithHeads
      rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors.heads .complex := depressed_holds_complex true

private def chartSample : String → ℂ := Function.update depressedCubicSample "q" (-1)

private theorem chart_sample_noninteger : ¬ ∃ k : ℤ, (3 / 2 : ℂ) = k := by
  rintro ⟨k, hk⟩
  have hr := congrArg Complex.re hk
  norm_num at hr
  have h : (2 : ℝ) * k = 3 := by linarith
  have hi : (2 : ℤ) * k = 3 := by exact_mod_cast h
  omega

private theorem chart_sample_conds (E : HeadInterpretation ℂ) (w : Bool) :
    ∀ c ∈ (depressedCubicRule w).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) chartSample c := by
  have h2 (y : ℂ) : ∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → y ≠ 0) := ⟨2, by norm_num, by norm_num⟩
  have h3 (y : ℂ) : ∃ n : ℤ, (3 : ℂ) = n ∧ (n < 0 → y ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  have hi : (𝕀 E).toInt? (3 / 2) = none := by
    cases h : (𝕀 E).toInt? (3 / 2) with
    | none => rfl
    | some k => exact (chart_sample_noninteger ⟨k, ((𝕀 E).toInt?_eq _ _).1 h⟩).elim
  cases w <;> simp [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, chartSample, depressedCubicSample, intValue_complex_two, intValue_complex_three,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_ofNat, h2, h3, hi] <;> norm_num

private theorem chart_sample_body (E : HeadInterpretation ℂ) (w : Bool) :
    ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update chartSample "x" x)
      (depressedCubicRule w).body := by
  have hC : Continuous (cP chartSample) := by unfold cP; fun_prop
  have hV : Continuous (fun x : ℂ => 1 + x) := by fun_prop
  have hP₀ : cP chartSample 0 ∈ Complex.slitPlane := by
    left; norm_num [cP, chartSample, depressedCubicSample]
  have hV₀ : (1 : ℂ) + 0 ∈ Complex.slitPlane := by left; norm_num
  filter_upwards [hC.continuousAt (Complex.isOpen_slitPlane.mem_nhds hP₀),
    hV.continuousAt (Complex.isOpen_slitPlane.mem_nhds hV₀)] with x hx hv
  have h3 : ∃ n : ℤ, (3 : ℂ) = n ∧ (n < 0 → x ≠ 0) := ⟨3, by norm_num, by norm_num⟩
  simp [cP, chartSample, depressedCubicSample] at hx
  cases w <;> simp [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
    rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, DefinedWithPowers, evalWithPowers,
    PowerExtension.complexWithHeads, PowerExtension.complex, chartSample, depressedCubicSample,
    intValue_complex_three, Complex.cpow_ofNat, h3, hx, hv]
  exact .inl hv


private theorem depressed_chart_applies (E : HeadInterpretation ℂ) (w : Bool) :
    let r := depressedCubicComplexRule w
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  refine ⟨chartSample, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with h | h
    · exact chart_sample_conds E w c h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact (depressed_root_complex E _).2 (by norm_num [cP, chartSample, depressedCubicSample])
      · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, chartSample, depressedCubicSample]
      · norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, chartSample]
  have hL : cL chartSample 0 ∈ Complex.slitPlane := by
    left; norm_num [cL, chartSample, depressedCubicSample]
  have hQ : cQ chartSample 0 ∈ Complex.slitPlane := by
    left; norm_num [cQ, chartSample, depressedCubicSample]
  have hcL : Continuous (cL chartSample) := by unfold cL; fun_prop
  have hcQ : Continuous (cQ chartSample) := by unfold cQ; fun_prop
  filter_upwards [chart_sample_body E w,
    hcL.continuousAt (Complex.isOpen_slitPlane.mem_nhds hL),
    hcQ.continuousAt (Complex.isOpen_slitPlane.mem_nhds hQ)] with x hx hl hq
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hx, ?_⟩
  intro e he
  change e ∈ [depressedCubicChartLeft, depressedCubicChartRight] at he

  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨(depressed_chart_read E _ x).1.1, (depressed_chart_read E _ x).1.2.symm ▸ hl⟩
  · exact ⟨(depressed_chart_read E _ x).2.1.1, (depressed_chart_read E _ x).2.1.2.symm ▸ hq⟩

theorem rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_01Rule005CubicPowerRewritingComplexRootFactors
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := depressed_chart_applies E false

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors_applies_complex (E : HeadInterpretation ℂ) :
    let r := rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingComplexRootFactors
    ∃ v : String → ℂ, (∀ c ∈ r.conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) v c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update v "x" x)
        (undefinedOnBranchCutsOf r.body r.offCutComplex) := depressed_chart_applies E true

private theorem depressed_sample_refutes_complex (w : Bool) :
    ¬ (depressedCubicRule w).HoldsForAllExponents .complex := by
  let E : HeadInterpretation ℂ := .none
  cases w
  all_goals
    apply not_reductionHoldsForAllExponents_of_result_not_defined chartSample 0
      (chart_sample_conds E _) (chart_sample_body E _)
    intro Φ h
    simp only [depressedCubicRule, rubi01_03_01Rule005CubicPowerRewriting,
      rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting] at h
    norm_num [DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, PowerExtension.complex,
      chartSample, depressedCubicSample, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.slitPlane,
      intValue_complex_two, intValue_complex_three, assignmentWithIntegralValues] at h

/-- At `x=0` with `(a,b,d,p)=(6,-7,1,3/2)`, the source base is `6`,
but the coefficient square root has radicand `-400` on the cut. -/
theorem rubi01_03_01Rule005CubicPowerRewriting_not_holds_complex :
    ¬ rubi01_03_01Rule005CubicPowerRewriting.HoldsForAllExponents .complex := depressed_sample_refutes_complex false

/-- The same cut in the coefficient square root with the regular weight `1+x`. -/
theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_not_holds_complex :
    ¬ rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.HoldsForAllExponents .complex := depressed_sample_refutes_complex true

/-- No source point is lost across the charts. A zero of the cubic sets up
synthetic division; each nonzero factor can independently be kept or negated. -/
theorem depressed_cubic_complex_chart_exists (a b d z : ℂ) (hd : d ≠ 0)
    (hz : a + b * z + d * z ^ 3 ∈ Complex.slitPlane) :
    ∃ r s q : ℂ, a + b * r + d * r ^ 3 = 0 ∧ (s = 1 ∨ s = -1) ∧ (q = 1 ∨ q = -1) ∧
      s * (z - r) ∈ Complex.slitPlane ∧
      q * (b + d * (z ^ 2 + r * z + r ^ 2)) ∈ Complex.slitPlane := by
  obtain ⟨r, hr⟩ := exists_depressed_cubic_root_complex a b hd
  have h : (z - r) * (b + d * (z ^ 2 + r * z + r ^ 2)) ≠ 0 :=
    depressed_cubic_factor hr z ▸ Complex.slitPlane_ne_zero hz
  have sign_chart (u : ℂ) (hu : u ≠ 0) :
      ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ s * u ∈ Complex.slitPlane := by
    by_cases hcut : u ∈ Complex.slitPlane
    · exact ⟨1, .inl rfl, by simpa using hcut⟩
    · have hreal : u.im = 0 := by by_contra hi; exact hcut (.inr hi)
      have hre : u.re ≠ 0 := by
        intro he
        exact hu (Complex.ext (by simpa using he) (by simpa using hreal))
      have hneg : u.re < 0 := lt_of_le_of_ne (le_of_not_gt (fun hp => hcut (.inl hp))) hre
      exact ⟨-1, .inr rfl, .inl (by simpa using neg_pos.mpr hneg)⟩
  obtain ⟨s, hs, hl⟩ := sign_chart _ (left_ne_zero_of_mul h)
  obtain ⟨q, hq, hq'⟩ := sign_chart _ (right_ne_zero_of_mul h)
  exact ⟨r, s, q, hr, hs, hq, hl, hq'⟩

end OSR.Rubi

module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
public import OSR.Toolkit.EllipticQuarticCharts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Elliptic
import OSR.Toolkit.EllipticRoot

@[expose] public section

/-! The real quartic elliptic E rule on the interior of the written inverse-sine chart. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Use the actual interior inverse-sine domain, not a global sign test on the leading coefficient. -/
def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart : CalculusRule := { rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate with
  id := "integration.rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.3 (d+e x^2)^q (a+b x^2+c x^4)^p:83"
  offCutReal := [quarticArcsinCut]
  conditions := [.ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.pow (.var "a") (.int (-1)))),
    .gt (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))))) (.int 0)] }

noncomputable def rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart.heads : List HeadSemantics := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate.heads

private abbrev chart := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart

private theorem quartic_arcsin_e_leaves_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      chart.x chart.conditions chart.body chart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [definedWithPowers_undefinedOnBranchCutsOf_real, chart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart,
    rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, List.mem_singleton, forall_eq, quarticArcsinCut] at hcs ⊢
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    intValue?_two_real, intValue?_neg_one_real, pow_four_real, pow_four_defined_iff_true] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c at *
  have ha : 0 < a := by tauto
  have hΔ : 0 ≤ b ^ 2 + -(4 * a * c) := by have h := hcs.1; rcases h with h | h <;> linarith
  have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < a + b * v ^ 2 + c * v ^ 4 := by
    have h : Continuous fun v : ℝ => a + b * v ^ 2 + c * v ^ 4 := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simpa using ha)
  have hV : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + (b + -√(b ^ 2 + -(4 * a * c))) * v ^ 2 * (2 * a)⁻¹ := by
    have h : Continuous fun v : ℝ => 1 + (b + -√(b ^ 2 + -(4 * a * c))) * v ^ 2 * (2 * a)⁻¹ := by fun_prop
    exact h.continuousAt.eventually_const_lt (by simp)
  refine ⟨0, ⟨hQ.mono fun _ hq => hq.le, hQ.mono fun _ hq => .inl (Real.sqrt_pos.2 hq).ne'⟩,
    ⟨by linarith, .inl ha.ne'⟩, ?_⟩
  simpa only [mul_inv_rev, mul_comm (2⁻¹ : ℝ)] using hV


theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart.heads rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart .real := by
  refine ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => ⟨quartic_arcsin_e_leaves_point E, ?_⟩⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts,
    CalculusRule.HoldsForIntegrandWithPowers, chart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate]
  intro env hcs t hFt
  have ht := hFt.mono fun _ hv => (definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hv
  have hF := ht.mono fun _ h => h.1
  have ho := ht.mono fun _ h => h.2
  simp only [evalWithPowers_undefinedOnBranchCutsOf]
  have K := PowerDerivativeLaws.realWithHeads E
  have hvE : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.realEllipticE φ m :=
    (EllipticEHeadHasItsMeaning.real hE).val
  have hdE : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.RealEllipticEDomain φ m :=
    (EllipticEHeadHasItsMeaning.real hE).dom
  simp [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, quarticArcsinCut, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hvE, hdE, K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    pow_four_real, pow_four_defined_iff_true] at hcs hF ho ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨A, hA⟩ : ∃ f : ℝ → ℝ, ∀ v, a + b * v ^ 2 + c * v ^ 4 = f v := ⟨_, fun _ => rfl⟩
  have dA : HasDerivAt A (2 * b * t + 4 * c * t ^ 3) t := by
    rw [show A = fun v => a + b * v ^ 2 + c * v ^ 4 from funext fun v => (hA v).symm]
    exact (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add (((hasDerivAt_id' t).fun_pow 4).const_mul _)).congr_deriv (by simp; ring)
  simp only [hA] at hF ⊢
  obtain ⟨hd, ⟨-, hs0⟩, ha, c0, ⟨-, hed⟩⟩ := hcs
  obtain ⟨h1, h2⟩ := hF
  have h : ∀ᶠ v in 𝓝 t, 0 < A v := h2.mono fun v hv => pos_of_sqrt_ne (ne_zero_of_or_pow_neg_one_defined_real hv id)
  have pA := h.self_of_nhds
  have hr2 := Real.sq_sqrt (show 0 ≤ b ^ 2 + -(4 * a * c) by rcases hd with hd | hd <;> linarith)
  have a0 := ha.ne'
  generalize √(b ^ 2 + -(4 * a * c)) = r at *
  obtain ⟨p, hp⟩ : ∃ p, b + r = 2 * a * p := ⟨(b + r) / (2 * a), by field_simp⟩
  obtain ⟨n, hn⟩ : ∃ n, b + -r = 2 * a * n := ⟨(b + -r) / (2 * a), by field_simp⟩
  have hrn : r = a * (p - n) := by linear_combination (hp - hn) / 2
  have hb : b = a * (p + n) := by linear_combination (hp + hn) / 2
  have hc : c = a * (p * n) := by
    have : 4 * a * (c - a * (p * n)) = 0 := by rw [hrn, hb] at hr2; linear_combination hr2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h (by simp [a0])
    · linarith
  have eA : ∀ v, A v = a * ((1 + n * v ^ 2) * (1 + p * v ^ 2)) := fun v => by
    rw [← hA, hb, hc]; ring
  obtain ⟨n', hn'⟩ : ∃ n', n = -n' := ⟨-n, (neg_neg n).symm⟩
  subst hn'
  have hs : 0 < n' := by
    have : (b + -r) * a⁻¹ = -(2 * n') := by rw [hn]; field_simp
    rw [this] at hs0; linarith
  have e0 : r + -b = 2 * a * n' := by linear_combination -hn
  have e1 : (2 * a * n') * (a⁻¹ * 2⁻¹) = n' := by field_simp
  have e2 : (2 * a * p) * (2 * a * -n')⁻¹ = -(p * n'⁻¹) := by field_simp
  have e3 : ∀ v, 1 + 2 * a * -n' * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + -n' * v ^ 2 := fun v => by field_simp
  have e4 : ∀ v, 1 + 2 * a * p * v ^ 2 * (a⁻¹ * 2⁻¹) = 1 + p * v ^ 2 := fun v => by field_simp
  simp only [hp, hn, e0, e1, e2, e3, e4] at *
  have hN : ∀ᶠ v in 𝓝 t, 0 < 1 + -n' * v ^ 2 := ho.2
  have hP : ∀ᶠ v in 𝓝 t, 0 < 1 + p * v ^ 2 := (h.and hN).mono fun v hv =>
    pos_second_quartic_arcsin_factor ha hv.2 hv.1 (eA v)
  have hp0 : p ≠ 0 := by intro hz; simp [hc, hz] at c0
  have hq2 := Real.sq_sqrt hs.le
  have hq := Real.sqrt_pos.2 hs
  have e5 : ∀ v, 1 - (√n' * v) ^ 2 = 1 + -n' * v ^ 2 := fun v => by rw [mul_pow, hq2]; ring
  have e6 : ∀ v, 1 - -(p * n'⁻¹) * (√n' * v) ^ 2 = 1 + p * v ^ 2 := fun v => by
    rw [mul_pow, hq2]; field_simp; ring
  have h' : ∀ᶠ v in 𝓝 t, 0 < A v ∧ 0 < 1 + -n' * v ^ 2 := h.and hN
  have hle := hN.mono fun v hv => neg_one_le_and_le_one_of_sq_eq (y := √n' * v) rfl (by rw [e5]; exact hv.le)
  have hl1 := hle.mono fun v hv => hv.1
  have hl2 := hle.mono fun v hv => hv.2
  have hdm : ∀ᶠ v in 𝓝 t, Heads.RealEllipticDomain (Real.arcsin (√n' * v)) (-(p * n'⁻¹)) :=
    (hle.and hP).mono fun v hv => realEllipticDomain_arcsin hv.1.1 hv.1.2 (by rw [e6]; exact hv.2)
  have dq : HasDerivAt (fun v => √n' * v) √n' t := by simpa using (hasDerivAt_id t).const_mul √n'
  have dF := hasDerivAt_realEllipticE_comp (g := fun v => Real.arcsin (√n' * v)) 
    (hasDerivAt_arcsin_of_sq (w := fun v => √n' * v) dq rfl (by rw [e5]; exact hN.self_of_nhds))
    (by rw [Real.sin_arcsin hl1.self_of_nhds hl2.self_of_nhds, e6])
  have hr' : r ^ 2 = b ^ 2 + -(4 * a * c) := hr2
  have hn0 : 2 * a * -n' ≠ 0 := by simp [a0, hs.ne']
  have hdE := hdm.mono fun v h => (Or.inr h : Heads.RealEllipticEDomain _ _)
  have he : e = p * d := by
    rw [hc] at hed
    have : 2 * a * n' * (e - p * d) = 0 := by linear_combination hed
    linarith [(mul_eq_zero.1 this).resolve_left (by positivity)]
  refine ⟨by ell_dom (h'.and hP), ?_⟩
  refine ((dF.const_mul (e / (√n' * p * √a))).congr_of_eventuallyEq
    ((hN.and hP).mono fun v hv => ?_)).congr_deriv ?_
  · dsimp only
    have h1 := hv.1
    have h2 := hv.2
    rw [eA, hc, Real.sqrt_mul ha.le, Real.sqrt_mul h1.le]
    have q1 := Real.sq_sqrt ha.le
    have := Real.sqrt_pos.2 h1
    have := Real.sqrt_pos.2 h2
    have := Real.sqrt_pos.2 ha
    generalize √(1 + -n' * v ^ 2) = X at *
    generalize √a = W at *
    generalize √n' = Z at *
    rw [← q1, ← hq2]
    field_simp
  · rw [e5, eA, he, Real.sqrt_mul ha.le, Real.sqrt_mul (hN.self_of_nhds).le,
      show d + p * d * t ^ 2 = d * (1 + p * t ^ 2) by ring]
    have q1 := Real.sq_sqrt hP.self_of_nhds.le
    have := Real.sqrt_pos.2 hP.self_of_nhds
    have := Real.sqrt_pos.2 (hN.self_of_nhds)
    generalize √(1 + p * t ^ 2) = X at *
    rw [← q1]
    field_simp

/-- The inside component survives when the written quartic has two positive squared roots. -/
theorem rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart_instance (E : HeadInterpretation ℝ) :
    let env : String → ℝ := fun k => if k = "b" then -3 else if k = "a" ∨ k = "d" then 2
      else if k = "e" then -1 else 1
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
    DefinedWithPowers I P (Function.update env "x" 0)
      (undefinedOnBranchCutsOf r.body r.offCutReal) := by
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerateOnWrittenArcsinChart, rubi01_02_02_03Rule045QuadraticBinomialOverSqrtQuarticTrinomialClosedFormNondegenerate, definedWithPowers_undefinedOnBranchCutsOf_real]
  norm_num [quarticArcsinCut, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_two_real, intValue?_neg_one_real,
    PowerExtension.realWithHeads, PowerExtension.real, pow_four_real, pow_four_defined_iff_true, Function.update, Real.sqrt_ne_zero', Real.sqrt_one]

end OSR.Rubi

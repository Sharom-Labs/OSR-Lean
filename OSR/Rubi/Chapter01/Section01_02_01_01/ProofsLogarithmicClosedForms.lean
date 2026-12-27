module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule012AndUnreleasedRule015AndVersion4_16Rules004To008
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The quadratic reciprocal off the two logarithms' cuts. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts : CalculusRule := { rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm with
  id := "integration.rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts"
  offCutComplex := [.var "x", (.app2 .mul (.fn "k" (.args [(.var "b"), (.var "c")])) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))]
  description := "Quadratic reciprocal off the principal logarithms' cuts" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads

/-- Instance: `b = c = k(b,c) = 1`, at `x = 1`. -/
theorem rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts.heads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts.heads, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAwayFromBranchCuts, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm]
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have L := InterpretationLaws.complexWithHeads E
  refine ⟨?_, ?_⟩
  · refine branchCutsAreThin_of_varying_bases fun env hc t _ _ z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact ⟨.of_forall fun _ => trivial, HasNonzeroDerivativeNear.var t⟩
    · read_rule at hc ⊢
      casesm* _ ∧ _
      have hc0 : env "c" ≠ 0 := by assumption
      have hk : I.ext.fn "k" [env "b", env "c"] ≠ 0 := by assumption
      exact ⟨.of_forall fun _ => by assumption, (((HasNonzeroDerivativeNear.var t).const_mul hc0).const_add _).const_mul hk⟩
  intro env hc t hF
  have hc := L.allConditionsHold_of_conditions hc
  have hCuts := hF.mono fun x hx => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [List.forall_mem_cons] at hCuts
  read_rule at hc hCuts ⊢
  generalize env "b" = b, env "c" = c at hc hCuts ⊢
  have hK : I.ext.fnDefined "k" [b,c] := by tauto
  generalize I.ext.fn "k" [b,c] = k at hc hCuts ⊢
  obtain ⟨⟨-, hk⟩, hb, -⟩ := hc
  have hx := hCuts.mono fun x hx => hx.1
  have hy := hCuts.mono fun x hx => hx.2.2
  have ht := Complex.slitPlane_ne_zero hx.self_of_nhds
  have hl := right_ne_zero_of_mul (Complex.slitPlane_ne_zero hy.self_of_nhds)
  have H : HasDerivAt (fun x => k * (b + c * x)) (k * c) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul c).const_add b).const_mul k
  refine ⟨?_, ?_⟩
  · filter_upwards [hx, hy] with x hx hy
    exact ⟨⟨Complex.slitPlane_ne_zero hx, .inr (L.pow.defined_neg_one hb)⟩,
      ⟨hK, Complex.slitPlane_ne_zero hy⟩, .inr (L.pow.defined_neg_one hb)⟩
  · simp only [one_mul, L.pow.pow_two, L.pow.pow_neg_one]
    have D := ((Complex.hasDerivAt_log hx.self_of_nhds).mul_const b⁻¹).add
      ((((Complex.hasDerivAt_log hy.self_of_nhds).comp t H).const_mul (-1)).mul_const b⁻¹)
    refine D.congr_deriv ?_
    rw [show b * t + c * t ^ 2 = t * (b + c * t) by ring]
    generalize hq : b + c * t = Q at hl ⊢
    simp only [mul_inv]
    field_simp
    rw [← hq]
    ring

/-- Keep the real formula on its nonempty positive-logarithm domain. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain : CalculusRule := { rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm with
  id := "integration.rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain"
  conditions := rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.conditions ++ [.or (.gt (.app2 .mul (.fn "k" (.args [(.var "b"), (.var "c")])) (.var "b")) (.int 0))
    (.gt (.app2 .mul (.fn "k" (.args [(.var "b"), (.var "c")])) (.var "c")) (.int 0))]
  offCutReal := [.var "x", (.app2 .mul (.fn "k" (.args [(.var "b"), (.var "c")])) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))]
  description := "Quadratic reciprocal where both real logarithms have a nonempty common domain" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain.heads : List HeadSemantics := rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads

/-- Instance: `b = c = k(b,c) = 1`, at `x = 1`. -/
theorem rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain.heads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain.heads, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads], fun E _ => ?_⟩
  simp only [CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers, CalculusRule.awayFromBranchCuts, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormPositiveLogarithmDomain, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm]
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := InterpretationLaws.realWithHeads E
  refine ⟨?_, ?_⟩
  · intro env hc _
    have hc := L.allConditionsHold_of_conditions hc
    simp only [List.cons_append, List.nil_append] at hc
    read_rule at hc
    generalize eb : env "b" = b, ec : env "c" = c at hc ⊢
    have hK : I.ext.fnDefined "k" [b,c] := by tauto
    generalize ek : I.ext.fn "k" [b,c] = k at hc ⊢
    obtain ⟨⟨-, hk⟩, hb, hC, hp⟩ := hc
    let A := k * b
    let B := k * c
    have hB : B ≠ 0 := mul_ne_zero hk hC
    have choose : ∃ t : ℝ, 0 < t ∧ 0 < A + B * t := by
      by_cases h : 0 < B
      · refine ⟨(|A| + 1) / B, by positivity, ?_⟩
        rw [mul_div_cancel₀ _ h.ne']
        linarith [neg_abs_le A]
      · have hneg : B < 0 := lt_of_le_of_ne (le_of_not_gt h) hB
        have ha : 0 < A := (hp.imp And.right And.right).resolve_right h
        refine ⟨A / (-2 * B), div_pos ha (by linarith), ?_⟩
        field_simp [hB]
        linarith
    obtain ⟨t, ht, hq⟩ := choose
    have hD : ContinuousAt (fun x : ℝ => k * (b + c * x)) t := by fun_prop
    have he (x : ℝ) : k * (b + c * x) = A + B * x := by dsimp [A, B]; ring
    have hP := hD.eventually_mem (isOpen_Ioi.mem_nhds ((he t).symm ▸ hq))
    refine ⟨t, ?_⟩
    filter_upwards [isOpen_Ioi.mem_nhds ht, hP] with x hx hy
    refine (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨?_, ?_⟩
    · read_rule
      simp only [eb, ec]
      refine ⟨.inl ⟨2, (intValue?_eq_some_iff _ _).2 (by norm_num), by norm_num⟩, .inr ?_⟩
      apply L.pow.defined_neg_one
      rw [L.pow.pow_two, show b * x + c * x ^ 2 = x * (b + c * x) by ring]
      exact mul_ne_zero hx.ne' (right_ne_zero_of_mul hy.ne')
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨trivial, hx⟩
      · read_rule
        simp only [eb, ec, ek]
        refine ⟨hK, ?_⟩
        change 0 < I.ext.fn "k" [b, c] * (b + c * x)
        rw [ek]
        exact hy
  intro env hc t hF
  have hc := L.allConditionsHold_of_conditions hc
  have hCuts := hF.mono fun x hx => ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 hx).2
  rw [evalWithPowers_undefinedOnBranchCutsOf]
  simp only [List.forall_mem_cons] at hCuts
  simp only [List.cons_append, List.nil_append] at hc
  read_rule at hc hCuts ⊢
  generalize env "b" = b, env "c" = c at hc hCuts ⊢
  have hK : I.ext.fnDefined "k" [b,c] := by tauto
  generalize I.ext.fn "k" [b,c] = k at hc hCuts ⊢
  obtain ⟨⟨-, hk⟩, hb, -, -⟩ := hc
  have hx := hCuts.mono fun x hx => hx.1
  have hy := hCuts.mono fun x hx => hx.2.2
  have ht := hx.self_of_nhds.ne'
  have hl := right_ne_zero_of_mul (hy.self_of_nhds.ne')
  have H : HasDerivAt (fun x => k * (b + c * x)) (k * c) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul c).const_add b).const_mul k
  refine ⟨?_, ?_⟩
  · filter_upwards [hx, hy] with x hx hy
    exact ⟨⟨hx, .inr (L.pow.defined_neg_one hb)⟩,
      ⟨hK, hy⟩, .inr (L.pow.defined_neg_one hb)⟩
  · simp only [one_mul, L.pow.pow_two, L.pow.pow_neg_one]
    have D := ((Real.hasDerivAt_log ht).mul_const b⁻¹).add
      ((((Real.hasDerivAt_log hy.self_of_nhds.ne').comp t H).const_mul (-1)).mul_const b⁻¹)
    refine D.congr_deriv ?_
    rw [show b * t + c * t ^ 2 = t * (b + c * t) by ring]
    generalize hq : b + c * t = Q at hl ⊢
    simp only [mul_inv]
    field_simp
    rw [← hq]
    ring

/-- Use real logarithms of absolute values to keep the whole source domain. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm : CalculusRule := { rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm with
  id := "integration.rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm"
  result := (.app2 .add (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "b"), (.var "c")])) (.app2 .add (.var "b") (.app2 .mul (.var "c") (.var "x"))))))) (.pow (.var "b") (.int (-1)))))
  description := "Quadratic reciprocal with real logarithms of absolute values" }

/-- This variant uses the same head meanings as the original formula. -/
def rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.heads : List HeadSemantics := rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads

/-- Instance: `b = c = k(b,c) = 1`, at `x = -2`. -/
theorem rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.heads rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.heads, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm.heads], fun E _ => ?_⟩
  change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.conditions rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.body rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm.result
  intro env hc t hF
  let I := FieldInterpretation.real.withHeadInterpretation E
  have L := InterpretationLaws.realWithHeads E
  have hc := L.allConditionsHold_of_conditions hc
  simp only [rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedFormAbsoluteValueForm, rubi01_02_01_01Version4_16Rule008OneOverQuadraticClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [ln_defined_abs_real, ln_abs_real, abs_defined_real, L.pow.pow_two, L.pow.pow_neg_one, one_mul] at hF ⊢
  generalize env "b" = b, env "c" = c at hc hF ⊢
  have hK : I.ext.fnDefined "k" [b,c] := by tauto
  generalize I.ext.fn "k" [b,c] = k at hc hF ⊢
  obtain ⟨⟨-, hk⟩, hb, -⟩ := hc
  have hN := hF.mono fun x hx => show x ≠ 0 ∧ k * (b + c * x) ≠ 0 from by
    have hQ : b * x + c * x ^ 2 ≠ 0 := by
      rcases hx.2 with ⟨j, hj, h⟩ | h
      · have hj' : (-1 : ℝ) = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hj
        have : j = -1 := by exact_mod_cast hj'.symm
        exact h (by simp [this])
      · exact L.pow.ne_zero _ _ h
    rw [show b * x + c * x ^ 2 = x * (b + c * x) by ring] at hQ
    exact ⟨left_ne_zero_of_mul hQ, mul_ne_zero hk (right_ne_zero_of_mul hQ)⟩
  have ht := hN.self_of_nhds.1
  have hL := hN.self_of_nhds.2
  have hl := right_ne_zero_of_mul hL
  have H : HasDerivAt (fun x => k * (b + c * x)) (k * c) t := by
    simpa only [one_mul, mul_one, id] using (((hasDerivAt_id t).const_mul c).const_add b).const_mul k
  refine ⟨?_, ?_⟩
  · filter_upwards [hN] with x hx
    exact ⟨⟨⟨trivial, hx.1⟩, .inr (L.pow.defined_neg_one hb)⟩,
      ⟨⟨hK, trivial⟩, hx.2⟩, .inr (L.pow.defined_neg_one hb)⟩
  · have D := ((Real.hasDerivAt_log ht).mul_const b⁻¹).add
      ((((Real.hasDerivAt_log hL).comp t H).const_mul (-1)).mul_const b⁻¹)
    refine D.congr_deriv ?_
    rw [show b * t + c * t ^ 2 = t * (b + c * t) by ring]
    generalize hq : b + c * t = Q at hl ⊢
    simp only [mul_inv]
    field_simp
    rw [← hq]
    ring

end OSR.Rubi

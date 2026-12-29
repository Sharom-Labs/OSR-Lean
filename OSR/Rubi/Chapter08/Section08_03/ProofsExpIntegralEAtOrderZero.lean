module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_03.StatedRules001To027
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Heads.ExpIntegralE
import OSR.Rubi.Chapter08.Section08_03.Lemmas
public import OSR.Toolkit.AffineBranchCutDomain
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.IntegralFunctionsAffine
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-! # The order-zero exponential-integral rules on the written E1 chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def expIntegralEChart : Expr := affineBranchArgument "x" "a" "b"

/-- The order-zero formula where the written order-one integral has a value. -/
def rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart : CalculusRule := { rubi08_03Rule001ExpIntegralEClosedForm with
  id := "integration.rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart"
  legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:1"
  offCutReal := [expIntegralEChart]
  offCutComplex := [expIntegralEChart]
  conditions := [.eq (.var "n") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads : List HeadSemantics := rubi08_03Rule001ExpIntegralEClosedForm.heads

theorem rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart_holds_complex :
    rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads, AllHeadsHaveMeaning, Heads.expIntegralE], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads]))
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩
  · exact branchCutsAreThin_affine_argument (x := "x") (a := "a") (b := "b") (by decide) (by decide) (by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart])
  simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart, rubi08_03Rule001ExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head,
    ec.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [expIntegralEChart, affineBranchArgument, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hb⟩ := hcs
  subst n
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.expIntegralEDomain 1 := hF.2.mono fun _ h => Or.inl h
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  refine ⟨by simpa only [zero_add] using And.intro h1 (Or.inl hb : b ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined b (-1)), ?_⟩
  rw [zero_add]
  refine ((H.mul_const b⁻¹).fun_neg).congr_deriv ?_
  simp [hb, mul_assoc, neg_mul]

/-- The order-zero formula where the written order-one integral has a value. -/
def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart : CalculusRule := { rubi08_03Rule007LinearPowerTimesExpIntegralEReduction with
  id := "integration.rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart"
  legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  offCutComplex := [expIntegralEChart]
  conditions := [.eq (.var "n") (.int 0),
    .ne (.var "b") (.int 0)] }

noncomputable def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.heads : List HeadSemantics := rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads

theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart_holds_complex :
    rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads, AllHeadsHaveMeaning, Heads.expIntegralE], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.complex (hE.of_single_head (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads]))
  refine ⟨?_, reductionHoldsForAllExponents_undefinedOnBranchCutsOf complex_power_half_defined_iff_mem_slitPlane fun env hcs t hF => ?_⟩
  · exact branchCutsAreThin_affine_argument (x := "x") (a := "a") (b := "b") (by decide) (by decide) (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart])
  simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    ec.head, ec.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [expIntegralEChart, affineBranchArgument, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hb⟩ := hcs
  have hp := hF.1.1
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.expIntegralEDomain 1 := hF.2.mono fun _ h => Or.inl h
  simp only [zero_add] at ⊢
  have h2 : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine ((((H2.fun_mul H).mul_const b⁻¹).fun_neg).fun_add
    (H1.const_mul (d * m * b⁻¹))).congr_deriv ?_
  simp only [Function.comp, zero_add, add_neg_cancel, neg_mul]
  field_simp
  ring

/-- The order-zero formula where the written order-one integral has a value. -/
def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart : CalculusRule := { rubi08_03Rule007LinearPowerTimesExpIntegralEReduction with
  id := "integration.rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart"
  legacyId := some "rubi:8 Special functions/8.3 Exponential integral functions:7"
  offCutReal := [expIntegralEChart]
  conditions := [.eq (.var "n") (.int 0),
    .ne (.var "b") (.int 0),
    .or (.or (.or (.eq (.var "d") (.int 0)) (.int (.var "m")))
      (.gt (.app2 .mul (.var "b") (.var "d")) (.int 0))) (.gt (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d")) (.pow (.var "b") (.int (-1))))) (.int 0))] }

noncomputable def rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.heads : List HeadSemantics := rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads

/-- A positive argument lies in the order-zero source domain. -/
private theorem mem_realExpIntegralEDomain_zero_of_pos {y : ℝ} (hy : 0 < y) :
    y ∈ Heads.realExpIntegralEDomain 0 :=
  Or.inl hy

theorem rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart_holds_real :
    rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.HoldsForAllExponentsWithHeads rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads .real := by
  refine ⟨by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads, AllHeadsHaveMeaning, Heads.expIntegralE], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.heads, rubi08_03Rule001ExpIntegralEClosedForm.heads]))
  refine ⟨?_, antiderivativeHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_⟩
  · intro env hcs _
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart])
    have hn := hcs (.eq (.var "n") (.int 0)) (by simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart])
    have hn : env "n" = 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
    obtain ⟨x, hy⟩ := affine_has_positive_value (a := env "a") hb
    have hY := eventually_affine_pos hy
    refine ⟨x, hY.mono fun v hv => ?_⟩
    apply (definedWithPowers_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real _ _).2
    simp [expIntegralEChart, affineBranchArgument, rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart, rubi08_03Rule001ExpIntegralEClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, ec.dom, hn, hv, mem_realExpIntegralEDomain_zero_of_pos]
  simp [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart, rubi08_03Rule001ExpIntegralEClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, ec.head,
    ec.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [expIntegralEChart, affineBranchArgument, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨hn, hb⟩ := hcs
  subst n
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.realExpIntegralEDomain 1 := hF.2.mono fun _ h => Or.inl h
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  refine ⟨by simpa only [zero_add] using And.intro h1 (Or.inl hb : b ≠ 0 ∨ (PowerExtension.realWithHeads E).powDefined b (-1)), ?_⟩
  rw [zero_add]
  refine ((H.mul_const b⁻¹).fun_neg).congr_deriv ?_
  simp [hb, mul_assoc, neg_mul]

theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart_holds_real :
    rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.HoldsForAllExponentsWithHeads rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.heads .real := by
  refine ⟨by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads, AllHeadsHaveMeaning, Heads.expIntegralE], fun E hE => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have ec := Section08_03.ExponentialIntegralEDerivativeLaws.real (hE.of_single_head (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.heads, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction.heads]))
  refine ⟨?_, reductionHoldsForAllExponents_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real fun env hcs t hF => ?_⟩
  · intro env hcs hSource
    have hb := ne_zero_of_conditionHoldsWithPowers hcs "b" (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart])
    have hn := hcs (.eq (.var "n") (.int 0)) (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart])
    have hn : env "n" = 0 := by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hn
    have hh := hcs _ (by simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart]; right; right; rfl)
    have hh : ((env "d" = 0 ∨ (∃ k : ℤ, env "m" = k)) ∨ 0 < env "b" * env "d") ∨
        0 < env "c" - env "a" * env "d" / env "b" := by
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one,
        (FieldInterpretation.real.withHeadInterpretation E).toInt?_eq, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, hb, sub_eq_add_neg, div_eq_mul_inv] using hh
    have hS : 0 < env "d" / env "b" ↔ 0 < env "b" * env "d" := by
      simp only [div_pos_iff, mul_pos_iff, and_comm (a := 0 < env "d"), and_comm (a := env "d" < 0)]
    obtain ⟨y, hy, hy'⟩ : ∃ y : ℝ, 0 < y ∧ (PowerExtension.realWithHeads E).powDefined
        (env "c" - env "a" * env "d" / env "b" + (env "d" / env "b") * y) (env "m") := by
      by_cases hd : env "d" = 0
      · obtain ⟨t, ht⟩ := hSource
        have hp := ht.self_of_nhds
        simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart,
          rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, DefinedWithPowers, evalWithPowers, hd] at hp
        exact ⟨1, by norm_num, by simpa [hd] using hp.1⟩
      · exact (realPowerOnPositiveRay E (div_ne_zero hd hb)).2
          (((hh.imp (Or.imp_left (Or.resolve_left · hd)) id)).imp (Or.imp_right hS.mpr) id)
    let x := (y - env "a") / env "b"
    have hyx : 0 < env "a" + env "b" * x := by simpa only [x, affine_argument_at_preimage hb] using hy
    have hpx : (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * x) (env "m") := by
      simpa only [x, affine_weight_in_chart] using hy'
    have hY : ∀ᶠ v : ℝ in 𝓝 x, 0 < env "a" + env "b" * v :=
      eventually_affine_pos hyx
    have hP : ∀ᶠ v : ℝ in 𝓝 x, (PowerExtension.realWithHeads E).powDefined (env "c" + env "d" * v) (env "m") :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (K.defined_nhds _ _ hpx)
    refine ⟨x, (hY.and hP).mono fun v ⟨hv, hp⟩ => ?_⟩
    apply (definedWithPowers_undefinedOnBranchCutsOf pow_half_defined_iff_pos_real _ _).2
    simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, expIntegralEChart, affineBranchArgument, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, ec.dom, hn, hv, hp, mem_realExpIntegralEDomain_zero_of_pos]
  simp [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithIntegralValues,
    ec.head, ec.dom, K.pow_neg_one, CalculusRule.awayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hcs hF ⊢
  simp only [expIntegralEChart, affineBranchArgument, List.mem_cons, List.not_mem_nil, or_false, forall_eq, DefinedWithPowers, evalWithPowers, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, true_and, Filter.eventually_true] at hF
  generalize env "c" = c, env "d" = d, env "m" = m, env "n" = n, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hb, _⟩ := hcs
  have hp := hF.1.1
  have h1 : ∀ᶠ x in 𝓝 t, a + b * x ∈ Heads.realExpIntegralEDomain 1 := hF.2.mono fun _ h => Or.inl h
  simp only [zero_add] at ⊢
  have h2 : ∀ᶠ x in 𝓝 t, (PowerExtension.realWithHeads E).powDefined (c + d * x) (m + -1) :=
    eventually_pow_defined_of_int_shift K (-1) hp (by push_cast; rfl)
  refine ⟨by from_hyps, fun Φ H1 => ⟨by from_hyps, ?_⟩⟩
  have H := (ec.deriv _ _ h1.self_of_nhds).comp t (hasDerivAt_const_add_const_mul (a := a) (b := b))
  obtain ⟨hq, H2⟩ := linear_pow_eq_pow_pred_mul_and_hasDerivAt K hp.self_of_nhds
  refine ((((H2.fun_mul H).mul_const b⁻¹).fun_neg).fun_add
    (H1.const_mul (d * m * b⁻¹))).congr_deriv ?_
  simp only [Function.comp, zero_add, add_neg_cancel, neg_mul]
  field_simp
  ring

/-- At `x=0` the affine arguments are both `1`, at order `n=0` and weight `m=1`. -/
noncomputable def expIntegralEZeroSample (𝕜 : Type) [Zero 𝕜] [One 𝕜] (v : String) : 𝕜 :=
  if v = "n" ∨ v = "x" then 0 else 1

theorem rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList [(Heads.expIntegralE.sym, (Heads.expIntegralE.complex).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.conditions, ConditionHoldsWithPowers I P (expIntegralEZeroSample ℂ) c) ∧
      DefinedWithPowers I P (expIntegralEZeroSample ℂ) (rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.awayFromBranchCuts rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.offCutComplex).body := by
  have hz : (1 : ℂ) ∈ Heads.expIntegralEDomain 0 := Or.inl Complex.one_mem_slitPlane
  norm_num [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart, rubi08_03Rule001ExpIntegralEClosedForm, expIntegralEChart, affineBranchArgument, expIntegralEZeroSample, Heads.expIntegralE,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart_instance_complex :
    let E : HeadInterpretation ℂ := HeadInterpretation.ofList [(Heads.expIntegralE.sym, (Heads.expIntegralE.complex).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.conditions, ConditionHoldsWithPowers I P (expIntegralEZeroSample ℂ) c) ∧
      DefinedWithPowers I P (expIntegralEZeroSample ℂ) (rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.awayFromBranchCuts rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart.offCutComplex).body := by
  have hz : (1 : ℂ) ∈ Heads.expIntegralEDomain 0 := Or.inl Complex.one_mem_slitPlane
  norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnE1Chart, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, expIntegralEChart, affineBranchArgument, expIntegralEZeroSample, Heads.expIntegralE,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart_instance_real :
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(Heads.expIntegralE.sym, (Heads.expIntegralE.real).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.conditions, ConditionHoldsWithPowers I P (expIntegralEZeroSample ℝ) c) ∧
      DefinedWithPowers I P (expIntegralEZeroSample ℝ) (rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.awayFromBranchCuts rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart.offCutReal).body := by
  have hz : (1 : ℝ) ∈ Heads.realExpIntegralEDomain 0 := Or.inl (by norm_num)
  norm_num [rubi08_03Rule001ExpIntegralEClosedFormAtZeroOnE1Chart, rubi08_03Rule001ExpIntegralEClosedForm, expIntegralEChart, affineBranchArgument, expIntegralEZeroSample, Heads.expIntegralE,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

theorem rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart_instance_real :
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(Heads.expIntegralE.sym, (Heads.expIntegralE.real).getD (.point (fun _ => 0) (fun _ => False)))]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    (∀ c ∈ rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.conditions, ConditionHoldsWithPowers I P (expIntegralEZeroSample ℝ) c) ∧
      DefinedWithPowers I P (expIntegralEZeroSample ℝ) (rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.awayFromBranchCuts rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart.offCutReal).body := by
  have hz : (1 : ℝ) ∈ Heads.realExpIntegralEDomain 0 := Or.inl (by norm_num)
  norm_num [rubi08_03Rule007LinearPowerTimesExpIntegralEReductionAtZeroOnRealE1Chart, rubi08_03Rule007LinearPowerTimesExpIntegralEReduction, expIntegralEChart, affineBranchArgument, expIntegralEZeroSample, Heads.expIntegralE,
    HeadInterpretation.ofList, lookupMeaning, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    CalculusRule.awayFromBranchCuts, undefinedOnBranchCutsOf, PowerExtension.realWithHeads,
    Complex.mem_slitPlane_iff, intValue?_intCast, hz]

end OSR.Rubi

module

public import OSR.Rubi.Chapter03.Section03_01_02.StatedRules001To011
import Mathlib.Data.String.Basic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmCutValues
import OSR.Toolkit.LogarithmProducts

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_zero _root_.OSR.Toolkit.intValue_neg_one
open OSR OSR.Calculus Filter Topology

theorem Section03_01_02.rule009_applies_with_nonzero_integrand_real : ∃ (env : String → ℝ) (t : ℝ),
    (∀ guard ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions, guard.Holds .real env) ∧
    (∀ᶠ z in 𝓝 t, Defined .real (Function.update env "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body) ∧
    eval .real (Function.update env "x" t) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body ≠ 0 := by
  refine ⟨Toolkit.sampleValuesMNegOnePZeroElseOne,1,?_,?_,?_⟩
  · norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.variableExpression, Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne]
  · filter_upwards [lt_mem_nhds (zero_lt_one : (0:ℝ)<1)] with z hz
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, Defined, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne,hz,hz.ne']
  · norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, eval, FieldInterpretation.real, Toolkit.sampleValuesMNegOnePZeroElseOne]

/-- At -1 the OSR logarithm is defined throughout a neighbourhood. The
substituted primitive can be the identity and then the output is log itself. -/
theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution_not_holds_complex_integer_exponents : ¬ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.Holds .complex := by
  intro valid
  have guards : ∀ g ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions, g.Holds .complex Toolkit.sampleValuesMNegOnePZeroElseOne := by
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.variableExpression,Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.sampleValuesMNegOnePZeroElseOne]
  have dom : ∀ᶠ z in 𝓝 (-1:ℂ), Defined .complex (Function.update Toolkit.sampleValuesMNegOnePZeroElseOne "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body := by
    filter_upwards [isOpen_ne.mem_nhds (neg_ne_zero.mpr (one_ne_zero : (1:ℂ)≠0))] with z hz
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne,hz]
  have hs := (valid Toolkit.sampleValuesMNegOnePZeroElseOne guards (-1) dom).2 (fun _ z => z)
  have d := (hs (by
    intro i hi
    simp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, List.mem_singleton] at hi
    subst i
    simpa [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.mPlusOneExpression,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,substitutedValueAt,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne] using
      (hasDerivAt_id' (Complex.log (-1))))).2
  have hc : ContinuousAt Complex.log (-1) := by
    simpa [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.mPlusOneExpression,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,substitutedValueAt,assignmentWithSubstitutedIntegralValues,eval,FieldInterpretation.complex,Toolkit.sampleValuesMNegOnePZeroElseOne] using d.continuousAt
  exact CalculusAudit.not_continuousAt_log_of_neg_real (by norm_num) (by norm_num) hc

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution_holds_real_integer_exponents : rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.Holds .real := by
  intro env guards t source
  have hm := guards _ (show rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions[0]! ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.conditions by simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution])
  norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.variableExpression, Condition.Holds, Defined, eval, FieldInterpretation.real] at hm
  obtain ⟨m,hm⟩ := hm
  have atPoint := source.self_of_nhds
  norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, Toolkit.logarithmOfCTimesX, Toolkit.aPlusBTimesExpression, Toolkit.variableExpression, Toolkit.productExpression, Toolkit.sumExpression, Toolkit.powerExpression, Defined,eval,FieldInterpretation.real,hm] at atPoint
  obtain ⟨_,pos,p,hp,hbase⟩ := atPoint
  have hc : env "c" ≠ 0 := (mul_ne_zero_iff.mp pos.ne').1
  have em := (intValue?_eq_some_iff _ _).1 hm
  have hm1 : intValue? (env "m"+1)=some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];simp)
  let center := Real.log (env "c"*t)
  have hcval : substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t = center := by
    simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.variableExpression,Toolkit.productExpression,substitutedValueAt,eval,FieldInterpretation.real,center]
  constructor
  · intro j hj
    simp only [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution, List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real] at hz ⊢
      tauto
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t),
          Defined FieldInterpretation.real (Function.update env "x" u) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]!.2
      rw [hcval]
      by_cases pn : p<0
      · have openBase := (show ContinuousAt (fun u : ℝ => env "a"+env "b"*u) center by fun_prop).eventually_ne (hbase pn)
        filter_upwards [openBase] with u hu
        norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real,hp,hu]
      · filter_upwards with u
        norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,Defined,eval,FieldInterpretation.real,hp,pn]
  · intro Φ slopes
    have d := slopes _ (show rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]! ∈ rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals by simp [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution])
    change HasDerivAt (Φ "I1") (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t)) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.integrals[0]!.2) (substitutedValueAt FieldInterpretation.real env rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs "x" "I1" t) at d
    rw [hcval] at d
    norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,eval,FieldInterpretation.real,hp] at d
    refine ⟨?_,?_⟩
    · filter_upwards with z
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,assignmentWithSubstitutedIntegralValues,Defined,eval,FieldInterpretation.real,hm1,hc]
      exact zpow_ne_zero _ hc
    · change HasDerivAt (fun z => eval .real (assignmentWithSubstitutedIntegralValues .real env ["I1"] rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.substs Φ "x" z) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.result)
            (eval .real (Function.update env "x" t) rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution.body) t
      norm_num [rubi03_01_02Rule009XPowerTimesPowerOfLinearInLogSubstitution,Toolkit.logarithmOfCTimesX,Toolkit.aPlusBTimesExpression,Toolkit.mPlusOneExpression,Toolkit.variableExpression,Toolkit.productExpression,Toolkit.sumExpression,Toolkit.powerExpression,assignmentWithSubstitutedIntegralValues,substitutedValueAt,eval,FieldInterpretation.real,hm,hp,hm1]
      simpa only [mul_inv_rev, inv_zpow] using
        (Toolkit.hasDerivAt_comp_real_log_const_mul m (env "c") t ((env "a"+env "b"*center)^p) pos (Φ "I1") (by simpa only [← em] using d))

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **3.1.2 #8.** -/
theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hln : ¬ I.lnDefined 0) :
    ReductionHolds I "x" rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.conditions rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.body
      rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.result rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.integrals := by
  intro env hc t hF
  have heq := hc (.eq (.var "m") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))))
    (by simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting])
  rcases hkm : I.toInt? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkm] at h
  rcases hkn : I.toInt? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkn] at h
  have hmn : m = n - 1 := by
    have h := heq.2.2
    simp [eval] at h
    rw [Toolkit.eq_intCast_of_toInt hkm, Toolkit.eq_intCast_of_toInt hkn] at h
    have h' : ((m : ℤ) : 𝕜) = ((n - 1 : ℤ) : 𝕜) := by push_cast; linear_combination h
    exact_mod_cast h'
  have hw0 : ∀ w, Defined I (Function.update env "x" w) rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.body → w ≠ 0 := by
    intro w h hw
    subst hw
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, hkm, hkn] at h
    obtain ⟨hm, ⟨-, hl⟩, -⟩ := h
    have hn : n ≠ 0 := by omega
    rw [zero_zpow n hn, mul_zero] at hl
    exact hln hl
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hw0 w hw
    refine ⟨?_, hw.2⟩
    simp [Defined, eval, hkm, h0]
  · filter_upwards [hF] with w hw
    have h0 := hw0 w hw
    have h1 := hw.1
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, Defined, eval, assignmentWithIntegralValues, hkm, h0, Toolkit.toInt_neg_one] at h1 ⊢
    refine ⟨fun hm hd => ?_, zpow_ne_zero m h0⟩
    simp [hd] at h1
    omega
  · simp only [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun v => eval I (assignmentWithIntegralValues env (rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.integrals.map (·.1)) Φ "x" v)
        rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.result) =ᶠ[𝓝 t] fun v => env "d" ^ m * Φ "I1" v := by
      filter_upwards [hF] with w hw
      have h0 := hw0 w hw
      simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, eval, assignmentWithIntegralValues, hkm, Toolkit.toInt_neg_one]
      rw [mul_zpow]
      field_simp [zpow_ne_zero m h0]
      try simp
    refine ((hΦ.const_mul _).congr_deriv ?_).congr_of_eventuallyEq hfun
    simp [rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting, eval, hkm, Toolkit.toInt_neg_one]
    rw [mul_zpow]
    ring

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_real_integer_exponents : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.Holds .real :=
  rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.real (by simp [FieldInterpretation.real])

theorem rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_complex_integer_exponents : rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting.Holds .complex :=
  rubi03_01_02Rule008XPowerOverLogOfXPowerRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex (by simp [FieldInterpretation.complex])

end

end OSR.Rubi

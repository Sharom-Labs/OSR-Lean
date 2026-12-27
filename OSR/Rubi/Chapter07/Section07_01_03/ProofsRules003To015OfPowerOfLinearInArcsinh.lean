module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Toolkit.SampleValues
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_01.Lemmas
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.RootsOfQuadratics
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section07_01_03.false_of_arcsinh_lower_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals[1]!.2) : False := by
  norm_num [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+-(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inr hb)

theorem Section07_01_03.arcsinh_power_lowering_reduction_applies_at_zero :
    (∀ g∈rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false) "x" u) rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false) "x" 0) rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_not_holds_real_integer_exponents : ¬ rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true false) 0 Section07_01_03.arcsinh_power_lowering_reduction_applies_at_zero.1 Section07_01_03.arcsinh_power_lowering_reduction_applies_at_zero.2.1
  exact ⟨rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals[1]!, by simp [rubi07_01_03Rule006QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction],Section07_01_03.false_of_arcsinh_lower_power_residual_defined _ 0 0 Section07_01_03.arcsinh_power_lowering_reduction_applies_at_zero.2.1.self_of_nhds⟩

/-- No defined source and second residual can coexist in the integer-power interpreter. -/
theorem Section07_01_03.false_of_arcsinh_raise_power_residual_defined (env:String→ℝ) (t w:ℝ)
    (F:Defined FieldInterpretation.real (Function.update env "x" t) rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body)
    (H:Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals[1]!.2) : False := by
  norm_num [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real] at F H
  have P : ∃ a,intValue? (env "p")=some a := by grind
  have J : ∃ b,intValue? (env "p"+(1/2))=some b := by grind
  obtain ⟨a,ha⟩:=P
  obtain ⟨b,hb⟩:=J
  exact Toolkit.false_of_int_and_half_shift_int ha (Or.inl hb)

theorem Section07_01_03.arcsinh_power_reduction_nonvacuous_at_sample :
    (∀ g∈rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions,g.Holds .real (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true true)) ∧
    (∀ᶠ u in 𝓝 (0:ℝ),Defined FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true true) "x" u) rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body) ∧
    eval FieldInterpretation.real (Function.update (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true true) "x" 0) rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body≠0 := by
  refine ⟨?_,?_,?_⟩
  · norm_num [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]
  · filter_upwards [eventually_gt_nhds (by norm_num :(-1:ℝ)<0),eventually_lt_nhds (by norm_num :(0:ℝ)<1)] with z lo hi
    have pos : 0<1-z^2 := by nlinarith [mul_pos (by linarith:0<1+z) (by linarith:0<1-z)]
    have az : |z|≤1 := abs_le.mpr ⟨lo.le,hi.le⟩
    have nz : 1+ -(z^2)≠0 := by linarith
    have hypnz : 1+z^2≠0 := by positivity
    norm_num [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary,lo.le,hi.le,az,nz,hypnz,sq_nonneg]
  · norm_num [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary]

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_not_holds_real_integer_exponents : ¬ rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.Holds .real := by
  change ¬ ReductionHolds FieldInterpretation.real "x" rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals
  apply not_reductionHolds_of_residual_integrand_undefined (I:=FieldInterpretation.real) (_root_.OSR.Toolkit.sampleForInverseFunctionPowerBoundary true true) 0 Section07_01_03.arcsinh_power_reduction_nonvacuous_at_sample.1 Section07_01_03.arcsinh_power_reduction_nonvacuous_at_sample.2.1
  exact ⟨rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals[1]!, by simp [rubi07_01_03Rule008QuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction],Section07_01_03.false_of_arcsinh_raise_power_residual_defined _ 0 0 Section07_01_03.arcsinh_power_reduction_nonvacuous_at_sample.2.1.self_of_nhds⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real_integer_exponents : rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals
  intro env gs t source
  have g0:=gs _ (show rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions[0]! ∈ rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions by simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
  have g1:=gs _ (show rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions[1]! ∈ rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions by simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
  norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g1
  rcases hn:intValue? (env "n") with _ | j
  · have hs:=source.self_of_nhds
    simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have jpos : 0<j := by exact_mod_cast (show (0:ℝ)<(j:ℝ) by linarith)
  have hj : intValue? (env "n"+ -1)=some (j-1) := (intValue?_eq_some_iff _ _).2 (by push_cast;linarith)
  have E : env "e"=env "d"*((env "c")^2) := by linarith
  have pos : 0<1+((env "c")^2)*t^2 := by positivity
  have hs:=source.self_of_nhds
  norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have q:0≤env "d"+env "e"*t^2 := by tauto
  have hd:0≤env "d" := by
    have H:0≤env "d"*(1+((env "c")^2)*t^2) := by convert q using 1;rw [E];ring
    exact nonneg_of_mul_nonneg_left H pos
  have rq := Toolkit.sqrt_quadratic_eq_sqrt_mul_sqrt_one_add _ _ _ hd E
  let R : ℝ→ℝ := fun z=> Real.sqrt (1+((env "c")^2)*z^2)
  let P : ℝ→ℝ := fun z=> (env "a"+env "b"*Real.arsinh (env "c"*z))^j
  have rt : R t≠0 := (Real.sqrt_pos.mpr pos).ne'
  have cont:Continuous (fun z:ℝ=>1+((env "c")^2)*z^2) := by fun_prop
  have reg : ∀ᶠ z in 𝓝 t,0<1+((env "c")^2)*z^2 := (continuousAt_const (y:=0)).eventually_lt cont.continuousAt pos
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have aD : HasDerivAt (fun y:ℝ=>env "a"+env "b"*Real.arsinh (env "c"*y)) (((env "b"*env "c"))/R t) t := by
    apply ((((Real.hasDerivAt_arsinh (env "c"*t)).comp t line).const_mul (env "b")).const_add (env "a")).congr_deriv
    dsimp [R]
    simp only [mul_pow,neg_mul,sub_eq_add_neg,div_eq_mul_inv]
    ring
  have pD : HasDerivAt P (((env "b"*env "c"))*env "n"*(env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)/R t) t := by
    apply ((hasDerivAt_zpow j (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t aD).congr_deriv
    rw [en]
    ring
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro l hl
    simp only [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,List.mem_cons,List.not_mem_nil,or_false] at hl
    filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega
    have j1 : ¬ j-1<0 := by omega

    rcases hl with rfl | rfl <;> norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hn,hj,jn,j1,good.le,good.ne',rpos.ne'] at hz ⊢
  · filter_upwards [reg,source] with z good hz
    have rpos := Real.sqrt_pos.mpr good
    have jn : ¬ j<0 := by omega

    norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hn,assignmentWithIntegralValues,jn,good.le,good.ne',rpos.ne'] at hz ⊢;grind
  · have sr:=slopes _ (show rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals[0]!∈rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals by simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
    have ss:=slopes _ (show rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals[1]!∈rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals by simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction])
    norm_num [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction,Defined,eval,FieldInterpretation.real,hn,hj,assignmentWithIntegralValues] at sr ss ⊢
    have result := Toolkit.hasDerivAt_sqrt_mul_power_by_parts R P (Φ "I1") (Φ "I2") (Real.sqrt (env "d")) ((env "c")^2) ((env "b"*env "c")) (env "n")
      ((env "a"+env "b"*Real.arsinh (env "c"*t))^(j-1)) t rt (Real.sq_sqrt pos.le) (Toolkit.hasDerivAt_sqrt_one_add_mul_sq _ t pos) pD
      (by simpa only [sub_eq_add_neg] using sr)
      (by simpa only [P,R,neg_mul,div_eq_mul_inv] using ss)
    rw [rq t]
    apply result.congr_of_eventuallyEq
    filter_upwards [reg] with z hz
    have nz := (Real.sqrt_pos.mpr hz).ne'
    dsimp [R,P]
    rw [rq z]

    field_simp [nz]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1))))
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .ne (.var "n") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 12305
  description := "RUBI 7.1.3 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:2" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#2"

/-- integration.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.var "c") (.var "d")) (.int 0)]
  priority := 19374
  description := "RUBI 7.1.3 #7"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n:7" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.3 (d+e x^2)^p (a+b arcsinh(c x))^n.m#7"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.conditions
    rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals
    rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "n" := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "c" * env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.var "d")) (.int 0)) (by simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hn] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 := by
    intro w h
    simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    exact h
  have hD0 := hD t hF.self_of_nhds
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs "x" "I1" t =
      Real.arsinh (env "c" * t) := by
    simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards with w
      intro g hg
      simp only [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      simp [Defined, eval, FieldInterpretation.real]
    · filter_upwards with u
      simp [Defined, eval, FieldInterpretation.real, hkn, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hW]
    · simp only [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
            RealFunctions.sech (Real.arsinh (env "c" * t))) (Real.arsinh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkn,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have h := (hΦ'.comp t (Toolkit.hasDerivAt_arsinh_mul (env "c") t)).const_mul (env "c" * env "d")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.integrals.map (·.1))
            rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.substs Φ "x" w) rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.result) =
          fun w => (env "c" * env "d")⁻¹ * Φ "I1" (Real.arsinh (env "c" * w)) := by
        funext w
        simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate.body =
          (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
        simp [rubi07_01_03Rule009PowerOfLinearInArcsinhOverQuadraticBinomialSubstitutionNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hQ : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hQ).ne'
      have hS2 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ^ 2 = 1 + env "c" ^ 2 * t ^ 2 :=
        Real.sq_sqrt hQ.le
      have hcz : env "c" ≠ 0 := left_ne_zero_of_mul hW
      have hd : env "d" ≠ 0 := right_ne_zero_of_mul hW
      rw [RealFunctions.sech, Real.cosh_arsinh, mul_pow, hrel]
      have hD1 : env "d" + env "c" ^ 2 * env "d" * t ^ 2 ≠ 0 := by rwa [hrel] at hD0
      generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 + env "c" ^ 2 * t ^ 2) = S at hS0 hS2 ⊢
      field_simp
      rw [hS2]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.body
    rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.result
  intro env hc t hF
  have hrel : env "e" = env "c" ^ 2 * env "d" := by
    have h := hc (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")))
      (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW : env "b" * env "c" * (env "n" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n")
      (.int 1))) (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨hb, hcz⟩, hn1⟩ := hW'
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  have hn : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have en1 : intValue? (env "n" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hk1' : k + 1 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.body →
      (k < 0 → env "a" + env "b" * Real.arsinh (env "c" * w) ≠ 0) ∧
        0 < env "d" + env "e" * w ^ 2 := by
    intro w h
    simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    refine ⟨h.1, ?_⟩
    have hs : Real.sqrt (env "d" + env "e" * w ^ 2) ≠ 0 := by tauto
    exact Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs))
  obtain ⟨hA0, hT0⟩ := hD t hF.self_of_nhds
  have hdpos : 0 < env "d" := by
    have h1 : 0 < 1 + env "c" ^ 2 * t ^ 2 := by positivity
    have : env "d" + env "e" * t ^ 2 = env "d" * (1 + env "c" ^ 2 * t ^ 2) := by
      rw [hrel]; ring
    rw [this] at hT0
    exact pos_of_mul_pos_left hT0 h1.le
  have hsd : Real.sqrt (env "d") ≠ 0 := (Real.sqrt_pos.mpr hdpos).ne'
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    obtain ⟨hAw, hTw⟩ := hD w hw
    have hS : 0 < 1 + env "c" ^ 2 * w ^ 2 := by positivity
    simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hb, hcz, hn1, hS.le,
      hTw.le, hTw.ne']
    exact fun h => hAw (hk1' h)
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.result) =
        fun w => (env "b" * env "c" * (env "n" + 1))⁻¹ * (Real.sqrt (env "d"))⁻¹ *
          (env "a" + env "b" * Real.arsinh (env "c" * w)) ^ (k + 1) := by
      funext w
      have hS0 : Real.sqrt (1 + env "c" ^ 2 * w ^ 2) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, en1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Section07_01.sqrt_add_mul_sq_eq_sqrt_mul_sqrt hrel hdpos.le w,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      field_simp
    rw [hfun]
    have hA := ((Toolkit.hasDerivAt_arsinh_mul (env "c") t).const_mul (env "b")).const_add (env "a")
    have hor : env "a" + env "b" * Real.arsinh (env "c" * t) ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases hk : k < 0
      · exact Or.inl (hA0 hk)
      · exact Or.inr (by omega)
    have hP := (hasDerivAt_zpow (k + 1) _ hor).comp t hA
    refine (hP.const_mul _).congr_deriv ?_
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.body =
        (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k *
          (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
      simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hEF, Section07_01.sqrt_add_mul_sq_eq_sqrt_mul_sqrt hrel hdpos.le t, show k + 1 - 1 = k by ring]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "n" + 1 := by rw [hn]; push_cast; ring
    rw [hkr]
    have hS0 : Real.sqrt (1 + env "c" ^ 2 * t ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    generalize (env "a" + env "b" * Real.arsinh (env "c" * t)) ^ k = R
    field_simp

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.3 #2: closed form. -/
theorem rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.conditions
      rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.body rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  subst he1
  have hban := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hba (fun x => by ring)
  have hbar4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hban.1
  have hbas4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbdu0 := ic.radicand_ne_zero_of_root_ne_zero hbc.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds)
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbar42 := ic.root_sq _ hbar4.self_of_nhds
  have hbas4u0 := ic.radicand_ne_zero_of_root_ne_zero hbar4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds)
  have hbas40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas4.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbar4.self_of_nhds hbas4u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbc.self_of_nhds hbdu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbd0)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hba.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n * (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbar4 hbas4 hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize hz2 : a + b * z3 = z2 at *
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_complex : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

/-- 7.1.3 #5: splitting into two integrals. -/
theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.conditions
      rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.body rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.result
      rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba2 := ic.root_sq _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3] with x hba hbb hbc hbbr3 hbbs3
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  rcases eq_or_ne d 0 with rfl | hsp
  · have hz0 : I.root 0 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by simpa using hba2)
    simpa [hz0] using hasDerivAt_const t (0 : 𝕜)
  refine ((((((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _))).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v))
    hbc.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2)
    hbb.self_of_nhds (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add
    _))).mul_const _).fun_add (((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h1).fun_neg)).fun_add ((((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2)
    (ic.root _ hba.self_of_nhds (by grind)) ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add
    _)).fun_mul ((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr3.self_of_nhds hbbs3u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbbs30)).const_mul
    _).fun_mul h2)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1]
  clear hba hbb hbc hbbr3 hbbs3 hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize hz3 : a + b * z3 = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real :=
  rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_03Rule005SqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.1.3 #10: rewriting as another integral. -/
theorem rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1, -, -⟩ := hcs
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbb (fun x => by ring)
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbbn.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbbr3 hbbs3 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (d + e * t ^ 2) p = W2 at *
  generalize hz1 : d + e * t ^ 2 = z1 at *
  generalize hz3 : a + b * z2 = z3 at *
  field_simp

theorem rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_03Rule014QuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.1.3 #11: rewriting as the same integral. -/
theorem rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.conditions
      rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.body rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.result
      rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_real : rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .real :=
  rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_complex : rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_03Rule015QuadraticBinomialPowerTimesPowerOfLinearInArcsinhUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A base raised to `3/2` (not an integer) is defined only when it is positive. -/
theorem Section07_01_03.pos_of_rpow_three_halves_defined {u : ℝ}
    (h : (∃ n, FieldInterpretation.real.toInt? (3 * 2⁻¹) = some n ∧ (n < 0 → ¬u = 0)) ∨
      0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (3 * 2⁻¹ : ℝ) = ↑k) : 0 < u := by
  rcases h with ⟨m, hm, -⟩ | h | ⟨-, k, hk⟩
  · exact absurd ((FieldInterpretation.real.toInt?_eq _ _).1 hm) (Toolkit.three_halves_ne_intCast m)
  · exact h
  · exact absurd hk (Toolkit.three_halves_ne_intCast k)

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
theorem Section07_01_03.hasDerivAt_arsinh_const_mul (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

end

/-! Substitutions with a factor that is constant over ℝ -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_complex : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm, rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_real : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm, rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .add (.var "n") (.int 1))) (.int 0))]
    (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm, rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "n") (.int (-1))) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "n") (.int 0)) (by simp [rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_03Rule003PowerOfLinearInArcsinhOverSqrtQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end
end OSR.Rubi

namespace OSR.Rubi
section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

end
end OSR.Rubi

module

public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To161
public import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolic
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.integrals
  intro env gs t source
  have gE := gs _ (show rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions[0]! ∈ rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction])
  have gQ := gs _ (show rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions[1]! ∈ rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction])
  norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have hK : k < -1 := by exact_mod_cast (show (k:ℝ) < -1 by rwa [←eq])
  have shift : intValue? (env "q"+(1))=some (k+1) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at h
    have hc : env "c"≠0 := by tauto
    have hz : z≠0 := by tauto
    have line : HasDerivAt (fun y:ℝ => env "c"*y) (env "c") z := by simpa using (hasDerivAt_id' z).const_mul (env "c")
    have ct := mul_ne_zero hc hz
    have lo : -1 < (env "c"*z)⁻¹ := by rw [mul_inv_rev];tauto
    have hi : (env "c"*z)⁻¹ < 1 := by rw [mul_inv_rev];tauto
    have h := Toolkit.hasDerivAt_artanh_inv_and_ne_zero line ct lo hi
    have denEq : 1-(env "c"*z)^2=1 + -((env "c")^2*z^2) := by ring
    simp only [mul_inv_rev,denEq] at h
    exact ⟨hc,hz,h.1,h.2⟩
  obtain ⟨hc,ht,den,angle⟩ := point t source.self_of_nhds
  have base : (env "d"+env "e"*t^2)≠0 := by
    have h:=source.self_of_nhds
    norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at h
    grind
  have hd : (env "d")≠0 := by intro z; simp [EE,z] at base
  have hden : env "q"+1≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,shift,hden,hc,hd] at h ⊢
    grind
  · have sr := slopes _ (show rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.integrals[0]! ∈ rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction.integrals by simp [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction])
    norm_num [rubi07_03_04Rule034QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k+1) (env "d"+env "e"*t^2) (Or.inl base)).comp t qSlope
    have ans := (((pSlope.const_mul (-(env "b"))).mul_const ((4*(env "c")*(env "d")*((env "q")+1)^2)⁻¹)).add (((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "d")*((env "q")+1))⁻¹)).neg)).add (sr.const_mul ((2*(env "q")+3)*(2*(env "d")*((env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := zpow_add_one₀ base k
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^k = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,hd]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem Section07_03_04.sinh_artanh_inv_sq (y:ℝ) (hy:y≠0) (lo:-1<y⁻¹) (hi:y⁻¹<1) :
    (Real.sinh (Real.artanh y⁻¹))^2 = (y^2-1)⁻¹ := by
  have pos : 0<1-(y⁻¹)^2 := by nlinarith [mul_pos (by linarith : 0<1-y⁻¹) (by linarith : 0<1+y⁻¹)]
  have nz : (y^2-1) ≠0 := by intro k;apply pos.ne';rw [inv_pow,show y^2=1 by linarith];norm_num
  rw [Real.sinh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le,inv_pow]
  field_simp [hy,nz]

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_neg_half_eq_none _root_.OSR.Toolkit.intValue_real_inv_two_eq_none _root_.OSR.Toolkit.intValue_real_half_eq_none _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
open OSR OSR.Calculus

def rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate : CalculusRule := {rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution with id := rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution.id ++ "Nondegenerate", conditions := [.eq (Toolkit.sumExpression (Toolkit.productExpression (Toolkit.powerExpression (.var "c") (.int (2))) (.var "d")) (.var "e")) (.int (0)), .int (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .gt (.int (0)) (Toolkit.productExpression (.int (2)) (Toolkit.sumExpression (.var "q") (.int (1)))), .or (.int (.var "q")) (.gt (.var "d") (.int (0)))] ++ [.ne (.var "c") (.int 0)]}

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_zero
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.Holds .real := by
  change SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.body rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.result rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.substs
  intro env gs t source
  have g0 := gs _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions[0]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  have g2 := gs _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions[2]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  have gc := gs _ (show Condition.ne (.var "c") (.int 0) ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.conditions by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
  norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0 g2 gc
  have EE : env "e"=-((env "c")^2*(env "d")) := by linarith
  rcases hq:intValue? (env "q") with _ | q
  · have hs:=source.self_of_nhds
    simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hq] at hs
  rcases hp:intValue? (env "p") with _ | p
  · have hs:=source.self_of_nhds
    simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have bq : q < -1 := by exact_mod_cast (show (q:ℝ)< -1 by linarith)
  have h2 : intValue? (2*(env "q"+1))=some (2*(q+1)) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;rfl)
  have hs := source.self_of_nhds
  norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq] at hs
  have base : env "d"+env "e"*t^2 ≠0 := by grind
  have hd : env "d"≠0 := by intro z;simp [EE,z] at base
  have line : HasDerivAt (fun z:ℝ=>env "c"*z) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have lo : -1<env "c"*t := by tauto
  have hi : env "c"*t<1 := by tauto
  have pos : 0<1-(env "c"*t)^2 := by nlinarith [mul_pos (by linarith:0<1-env "c"*t) (by linarith:0<1+env "c"*t)]
  have angle := (Toolkit.hasDerivAt_artanh_of_mem lo hi).comp t line
  have sq : Real.cosh (Real.artanh (env "c"*t)) ^ 2 = (1-(env "c"*t)^2)⁻¹ := by
    rw [Real.cosh_artanh ⟨lo,hi⟩,div_pow,Real.sq_sqrt pos.le];simp
  have snz : Real.cosh (Real.artanh (env "c"*t)) ≠0 := by intro z;apply inv_ne_zero pos.ne';rw [←sq,z];norm_num
  have goodT := Real.continuous_cosh.continuousAt.eventually_ne snz
  have goodP : ∀ᶠ u in 𝓝 (Real.artanh (env "c"*t)), p<0 → env "a"+env "b"*u≠0 := by
    by_cases h:p<0
    · have hA : env "a"+env "b"*(Real.artanh (env "c"*t))≠0 := by grind
      have cont : Continuous (fun u:ℝ=>env "a"+env "b"*u) := by fun_prop
      filter_upwards [cont.continuousAt.eventually_ne hA] with z hz using fun _ => hz
    · exact Eventually.of_forall (fun _ z=>False.elim (h z))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,List.mem_singleton] at hj
    subst j
    constructor
    · filter_upwards [source] with z hz
      norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hq,hp] at hz ⊢;tauto
    · have E : substitutedValueAt FieldInterpretation.real env rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.substs "x" "I1" t = Real.artanh (env "c"*t) := by norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt]
      rw [E]
      filter_upwards [goodT,goodP] with z hz dz
      norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,hp,hq,h2,hz,dz]
      exact ⟨dz,zpow_ne_zero _ hz⟩
  · filter_upwards with z
    norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,assignmentWithSubstitutedIntegralValues,hp,hq,h2,hd,gc]
  · have sr := slopes _ (show rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals[0]! ∈ rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate.integrals by simp [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution])
    norm_num [rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitutionNondegenerate,rubi07_03_04Rule041QuadraticBinomialPowerTimesPowerOfLinearInArctanhSubstitution,Defined,eval,FieldInterpretation.real,substitutedValueAt,assignmentWithSubstitutedIntegralValues,hq,hp,h2] at sr ⊢
    have ans := (sr.comp t angle).const_mul ((env "d")^q*(env "c")⁻¹)
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · have hZ : (Real.cosh (Real.artanh (env "c"*t)))^(2*(q+1)) = ((1-(env "c"*t)^2)⁻¹)^(q+1) := by
        rw [zpow_mul]
        simp only [zpow_ofNat]
        rw [sq]
      rw [hZ,inv_zpow,inv_inv,zpow_add_one₀ pos.ne']
      have eB : env "d"+env "e"*t^2=env "d"*(1-(env "c"*t)^2) := by rw [EE];ring
      rw [eB,mul_zpow]
      generalize (1-(env "c"*t)^2)=W at pos ⊢
      field_simp [gc,pos.ne']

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

/-- integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:43"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10011
  description := "RUBI 7.3.1 #43"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:43" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#43"

/-- integration.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:44"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15415
  description := "RUBI 7.3.1 #44"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:44" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#44"

/-- integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:47"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10012
  description := "RUBI 7.3.1 #47"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:47" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#47"

/-- integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:51"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10014
  description := "RUBI 7.3.1 #51"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:51" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#51"

/-- integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:23"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10113
  description := "RUBI 7.3.4 #23"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:23" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#23"

/-- integration.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:24"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.int 2) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15411
  description := "RUBI 7.3.4 #24"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:24" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#24"

/-- integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:27"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10114
  description := "RUBI 7.3.4 #27"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:27" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#27"

/-- integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "x")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 3)) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.app2 .add (.var "q") (.int 1))) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.int 4) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.int (-1)) (.var "q"),
    .gt (.var "p") (.int 1),
    .ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)]
  priority := 10116
  description := "RUBI 7.3.4 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:31" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#31"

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.conditions rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.body rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.result rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.body rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.result rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, Defined, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
  · simp only [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.result) =
        fun w => eval I env (.var "a") * Φ "I1" w + eval I env (.var "b") * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01, eval, Toolkit.toInt_zero, Toolkit.toInt_one_eq_some, Toolkit.toInt_two, Toolkit.interpretation_toInt_three, Toolkit.toInt_four_eq_some, Toolkit.toInt_neg_one, Toolkit.interpretation_toInt_neg_two, Toolkit.interpretation_toInt_neg_three, Toolkit.interpretation_toInt_neg_four]
    try ring

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_real_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.Holds .real := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion.Holds .complex := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .real := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_complex_integer_exponents : rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01.Holds .complex := rubi07_03_04Rule047LinearInArctanhOverQuadraticBinomialExpansionCopyFrom07_03_01_holds_of_laws_integer_exponents FieldInterpretation.complex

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 4 * env "c" * env "d" * (env "q" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d"))
      (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hneg : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hW'
  obtain ⟨⟨⟨-, hcz⟩, hd⟩, hq1⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hk : k < -1 := by rw [hq] at hneg; exact_mod_cast hneg
  have e1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two] at h
    have hk0 : k < 0 := by omega
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, hb.1, hb.2.1, hb.2.2]
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hd, hq1,
      hb.1, hb.2.1, hb.2.2]
  · simp only [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => -env "b" * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (4 * env "c" * env "d" * (env "q" + 1) ^ 2)⁻¹ +
          -w * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
            (env "a" + env "b" * Real.artanh (env "c" * w)) * (2 * env "d" * (env "q" + 1))⁻¹ +
          (2 * env "q" + 3) * (2 * env "d" * (env "q" + 1))⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine ((((hP.const_mul (-env "b")).mul_const _).add (((((hasDerivAt_id' t).neg).mul hP).mul
      hA).mul_const _)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.neg_apply, add_sub_cancel_right]
    rw [Toolkit.real_zpow_succ_of _ _ (Or.inl hD0)]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    rw [hk1]
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
    have hD := Toolkit.one_sub_sq_ne_zero_of_mem hc1 hc2
    have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize Real.artanh (env "c" * t) = T
    rw [he]
    field_simp
    ring

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.conditions rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.body
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.result rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.integrals
  exact rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1, hB.2.2]
  · simp only [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)) ^ k *
            (2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
            (2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * 2⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul hc1 hc2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((((hasDerivAt_id' t).mul hP0).mul hQ).add (hP1.mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := Section07_03.one_sub_mul_sq_ne_zero hc1 hc2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hD2 : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 ≠ 0 := by
      have : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 = (1 - t ^ 2 * env "c" ^ 2) ^ 2 := by
        ring
      rw [this]; exact pow_ne_zero 2 hD'
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [hdenD, he']
    field_simp
    ring

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate.conditions rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate.body
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate.result rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b"))
      (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1)))
      (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, Toolkit.intValue_real_two] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    true_and] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hk1'' : ¬ k - 1 < 0 := by omega
  have hkp1 : ¬ k + 1 < 0 := by omega
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep' : intValue? (env "p" - 1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep'' : intValue? (-1 + env "p") = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (¬ env "c" = 0 ∧ ¬ w = 0) ∧
        (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) := by
    intro w h
    simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk0] at h
    tauto
  obtain ⟨hD0, ⟨-, ht0⟩, hc1, hc2⟩ := hBody t hF.self_of_nhds
  have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht0
  have h1 : -1 < (env "c" * t)⁻¹ := by rw [mul_inv_rev]; exact hc1
  have h2 : (env "c" * t)⁻¹ < 1 := by rw [mul_inv_rev]; exact hc2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hk1'', hB.1, hB.2.1,
      hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hBody w hw
    simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two, hb,
      hcz, hd, hp1, hk0, hkp1, hB.1, hB.2.1.2, hB.2.2.1, hB.2.2.2]
  · simp only [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t * (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
        ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, ep, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => w * (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ k *
            (2 * env "d" * (env "d" + env "e" * w ^ 2))⁻¹ +
          (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
            (2 * env "b" * env "c" * env "d" ^ 2 * (env "p" + 1))⁻¹ +
          -env "b" * env "c" * env "p" * 2⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, e1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k *
          ((env "d" + env "e" * t ^ 2) ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_inv hct h1 h2).const_mul (env "b")).const_add (env "a")
    have hP1 := (hasDerivAt_zpow (k + 1) _ (Or.inr (by omega))).comp t hA
    have hP0 := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t hA
    have hden : 2 * env "d" * (env "d" + env "e" * t ^ 2) ≠ 0 := by
      simp [hd, hD0]
    have hQ := ((Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t).const_mul
      (2 * env "d")).inv (by simpa [mul_assoc] using hden)
    refine (((((hasDerivAt_id' t).mul hP0).mul hQ).add (hP1.mul_const _)).add
      (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, add_sub_cancel_right]
    have hAk : (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ k =
        (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) *
          (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) := by
      have := Toolkit.real_zpow_succ_of (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) (k - 1)
        (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hAk]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    rw [hk1, ← hp]
    have hD := Section07_03.one_sub_mul_sq_ne_zero_of_inv_lt_one hct h1 h2
    have hD' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD
    have hD2 : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 ≠ 0 := by
      have : 1 - t ^ 2 * env "c" ^ 2 * 2 + t ^ 4 * env "c" ^ 4 = (1 - t ^ 2 * env "c" ^ 2) ^ 2 := by
        ring
      rw [this]; exact pow_ne_zero 2 hD'
    have hdenD : env "d" + env "e" * t ^ 2 = env "d" * (1 - env "c" ^ 2 * t ^ 2) := by
      rw [he']; ring
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)⁻¹) ^ (k - 1) = P
    generalize env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ = T
    rw [hdenD, he']
    field_simp
    ring

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.conditions rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.body
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.result rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionNondegenerate.integrals
  exact rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hqlt : env "q" < -1 := by
    have h := hc (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpgt : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : 4 * env "c" * env "d" * (env "q" + 1) ^ 2 ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d"))
      (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and,
    pow_eq_zero_iff] at hW'
  obtain ⟨⟨hcz, hd⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : k < -1 := by
    have : (k : ℝ) < -1 := hq ▸ hqlt
    exact_mod_cast this
  have hl : 1 < l := by
    have : (1 : ℝ) < l := hp ▸ hpgt
    exact_mod_cast this
  have hk0 : k < 0 := by omega
  have hk1 : k + 1 < 0 := by omega
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have hl2 : ¬ l - 2 < 0 := by omega
  have hl2' : ¬ l < 2 := by omega
  have eq1 : intValue? (env "q" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + -2) = some (l - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ^ 2 ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hk0, hl0, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hD0, h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, FieldInterpretation.real, eq1, hkp, Toolkit.intValue_real_two, hl0, hB.1, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hkq, ep2, Toolkit.intValue_real_two, hl2, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, eq1, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz,
      hd, hq1, hl1, hl0, hB.1, hB.2.1, hB.2.2]
  · simp only [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k + 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, eq1, hkp, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ k *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, hkq, ep2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => -(env "b" * env "p") * (4 * env "c" * env "d" * (env "q" + 1) ^ 2)⁻¹ *
              ((env "d" + env "e" * w ^ 2) ^ (k + 1) *
                (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (l - 1)) +
            w * (env "d" + env "e" * w ^ 2) ^ (k + 1) *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ l *
              -(2 * env "d" * (env "q" + 1))⁻¹ +
            (2 * env "q" + 3) * (2 * env "d" * (env "q" + 1))⁻¹ * Φ "I1" w +
            env "b" ^ 2 * env "p" * (env "p" - 1) * (4 * (env "q" + 1) ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, eq1, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l := by
      simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hDq := (hasDerivAt_zpow (k + 1) _ (Or.inl hD0)).comp t
      (hasDerivAt_real_const_add_const_mul_sq (env "d") (env "e") t)
    have hAl1 := (hasDerivAt_zpow (l - 1) _ (Or.inr (by omega))).comp t hA
    have hAl := (hasDerivAt_zpow l _ (Or.inr (by omega))).comp t hA
    refine ((((hDq.mul hAl1).const_mul _).add
      ((((hasDerivAt_id' t).mul hDq).mul hAl).mul_const _)).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    have eD : (env "d" + env "e" * t ^ 2) ^ (k + 1) =
        (env "d" + env "e" * t ^ 2) ^ k * (env "d" + env "e" * t ^ 2) := zpow_add_one₀ hD0 k
    have eA : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ 2 := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 2 (by omega)
      rwa [show l - 2 + ((2 : ℕ) : ℤ) = l by push_cast; ring] at this
    have eA1 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) *
          (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      have := Toolkit.real_zpow_add_natCast (env "a" + env "b" * Real.artanh (env "c" * t)) (l - 2) 1 (by omega)
      rwa [show l - 2 + ((1 : ℕ) : ℤ) = l - 1 by push_cast; ring, pow_one] at this
    have eA2 : (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 1 - 1) =
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) := by
      rw [show l - 1 - 1 = l - 2 by ring]
    have eD1 : (env "d" + env "e" * t ^ 2) ^ (k + 1 - 1) = (env "d" + env "e" * t ^ 2) ^ k := by
      rw [show k + 1 - 1 = k by ring]
    rw [eA2, eD1, eD, eA, eA1]
    have hkr : ((k + 1 : ℤ) : ℝ) = env "q" + 1 := by rw [hq]; push_cast; ring
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    have hl1r : ((l - 1 : ℤ) : ℝ) = env "p" - 1 := by rw [hp]; push_cast; ring
    rw [hkr, hlr, hl1r]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "d" + env "e" * t ^ 2) ^ k = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [he']
    field_simp
    ring

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate.conditions rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate.body
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate.result rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionNondegenerate.integrals
  exact rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #47: raising `q` by 1. -/
theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const
    _).fun_neg).fun_add (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2
  grind

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.3.1 #43: lowering `p` by 1. -/
theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbai] with x hba hbb hbc hbai
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc
    have hbc1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbc0 (by rw [h]; simp)
    have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p * (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbai hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.3.1 #44: lowering `p` by 1. -/
theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, ho1, ⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬d = 0 ∧ ¬d + (-(c ^ 2 * d)) * x ^ 2 = 0 ∨ P.powDefined
    (2 * d * (d + (-(c ^ 2 * d)) * x ^ 2)) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbbi] with x hba hbb hbc hbd hbbi
    have hba0 := hba.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbc0 := K.ne_zero _ _ hbc
    have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd
    have hbd1 : d + (-(c ^ 2 * d)) * x ^ 2 ≠ 0 := fun h => hbd0 (by rw [h]; simp)
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _))).fun_mul
    ((((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).const_mul _).fun_inv
    (by grind))).fun_add ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹))
    hd2.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _)).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbbi hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W3 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz5
  grind

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.3.1 #51: splitting into two integrals. -/
theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, hl1, hl2, hn1, ⟨hn2, hn3⟩, hn4⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬q + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hd1.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_neg)).fun_add
    (h1.const_mul _)).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q *
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W3 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + 1) = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : (q + 1) ^ 2 = w1 at *
  generalize hw2 : q + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz3
  grind

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

/-! Substitutions with a factor that changes sign -/

section

open OSR OSR.Calculus OSR.FractionalPower

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy_holds_complex : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy_holds_real : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy_holds_real_integer_exponents : rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy, rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule029PowerOfLinearInArctanhOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_complex : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_real : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction_holds_real_integer_exponents : rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "b")) (.var "c")) (.pow (.var "d") (.int 2))) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction, rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h1 := h (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      have h4 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule030PowerOfLinearInArccothOverQuadraticBinomialSquaredReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_complex : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_real : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_real_integer_exponents : rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule033QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_real_integer_exponents : rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.var "c")) (.var "d")) (.pow (.app2 .add (.var "q") (.int 1)) (.int 2))) (.int 0))]
    (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h1 := h (.gt (.int (-1)) (.var "q")) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h2 := h (.ne (.var "q") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      have h4 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule037QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k2) k2 (L.pow.ne_zero _ _ H8)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H7, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_real : rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .real := rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule051QuadraticBinomialPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.conditions rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.body rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.result rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, ⟨k2, rfl⟩, Hg1, H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x ^ 2) (e := (k1 : 𝕜)) (r := (d + e
      * x ^ 2) ^ k1) k1 (L.pow.ne_zero _ _ H6)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k2 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H7, H8⟩, hp2.1⟩, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_real : rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .real := rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_complex : rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule052QuadraticBinomialPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.conditions rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.body rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.result rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨H5, H6⟩, H7, H8⟩ := hF
  replace H7 := H7.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H7 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H7
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC
      * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * ((a + b * I.fn .arctanh (variableC * x)) ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H8 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7)))
  refine ⟨⟨⟨H5, hp5.1⟩, Or.inr hp1.1, H8⟩, ⟨⟨⟨⟨H5, hp2.1⟩, hr1, hn1⟩, ⟨H5, H6⟩, hr1, hn2⟩,
      ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H5 rfl, fun _ => (L.pow.ne_zero _ _ H7)⟩, ?_⟩
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H7))
  have hx2 : a + b * I.fn .arctanh (variableC * x) ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn4 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H5)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn5 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn3)) (hn4)
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x) ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := rubi07_03_04Rule035PowerOfLinearInArctanhOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.conditions rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.body rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.result rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = variableC, env "p" = p, env "d" = d, env "e" = e at *
  obtain ⟨hq1, Ho1, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨⟨⟨H5, H6⟩, H7⟩, H8, H9⟩ := hF
  replace H8 := H8.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H8 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := 3
      * 2⁻¹) (r := I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 H8
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC * x)⁻¹) ^ 2)⁻¹) 1 (-2) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H9 ⊢
  have hn1 : variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show variableC * d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = variableC * d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H2) (H3)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  have hn2 : d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := by
    rw [show d * I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = d * I.root (d + (-(variableC ^ 2 * d))
        * x ^ 2) 2 by ring]
    exact mul_ne_zero (H3) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8)))
  refine ⟨⟨⟨⟨H5, H6⟩, hp5.1⟩, Or.inr hp1.1, H9⟩, ⟨⟨⟨⟨⟨H5, H6⟩, hp2.1⟩, hr1, hn1⟩, ⟨⟨H5, H6⟩, H7⟩,
      hr1, hn2⟩, ⟨fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl, fun _ => (L.pow.ne_zero _ _ H8)⟩, ?_⟩
  have hn3 : x ≠ 0 := fun h => H5 (by linear_combination variableC * h)
  have hx1 : I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H8))
  have hx2 : a + b * I.fn .arctanh (variableC * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn4) (hn5)) (mul_ne_zero (pow_ne_zero _ H2) (pow_ne_zero _ hn3))
  have hx3 : d + (-(variableC ^ 2 * d)) * x ^ 2 ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize I.root (d + (-(variableC ^ 2 * d)) * x ^ 2) 2 = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : d + (-(variableC ^ 2 * d)) * x ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_real : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .real := rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.real .real

theorem rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_complex : rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction.HoldsForAllExponents .complex := rubi07_03_04Rule036PowerOfLinearInArccothOverQuadraticBinomialToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex .complex

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1
      * 1 + -1) (r := P.pow (a + b * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC
      * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + -1 * 2) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * ((a + b * I.fn .arctanh (variableC * x)⁻¹) ^ 2)⁻¹) 1 (-2) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : q + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : 4 * variableC * d * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * variableC * d * (q + 1) ^ 2 = 4 * variableC * d * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H2)) (pow_ne_zero _ hn1)
  have hn3 : 2 * d * (q + 1) ≠ 0 := by
    rw [show 2 * d * (q + 1) = 2 * d * (q + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (hn1)
  have hn4 : 4 * (q + 1) ^ 2 ≠ 0 := by
    rw [show 4 * (q + 1) ^ 2 = 4 * (q + 1) ^ 2 by ring]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hn1)
  refine ⟨⟨⟨hp1.1, ⟨H7, H8⟩, H9⟩, H6, ⟨H7, H8⟩, hp6.1⟩, ⟨⟨⟨⟨⟨⟨hp1.1, ⟨H7, H8⟩, hp2.1⟩, hn2⟩,
      ⟨hp1.1, ⟨H7, H8⟩, H9⟩, hn3⟩, hn3⟩, hn4⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl,
      fun _ => FunctionHasDerivativeAt.arctanh ic H8 rfl⟩, ?_⟩
  have hn5 : x ≠ 0 := fun h => H7 (by linear_combination variableC * h)
  have hx1 : a + b * I.fn .arctanh (variableC * x)⁻¹ ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn6 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H8) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn8 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn6) (hn7)) (mul_ne_zero (pow_ne_zero _ H5) (pow_ne_zero _ hn5))
  have hn9 : q + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : 1 + -(variableC * x)⁻¹ ^ 2 = D2 at *
  generalize eD3 : q + 1 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real := rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex :=
    rubi07_03_04Rule038QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.body rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.result
        rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, H6, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩,
      ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real
    := rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.conditions rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.body
        rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.result rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, H6, H7⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p * (a + b * I.fn .arctanh (variableC * x))) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)) p) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, H6, hp2.1⟩, ⟨⟨⟨⟨hp1.1, H6, hp2.1⟩, hn2⟩, hn3⟩, fun _ => FunctionHasDerivativeAt.arctanh ic H6 rfl⟩,
      ?_⟩
  have hn4 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) - 1) * h)
  have hn5 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H6)
      (by linear_combination (-(variableC * x) + 1) * h)
  have hn6 : 1 + -(variableC * x) ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x) ^ 2 = (-1) * (variableC * x - 1) * (variableC * x + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn4)) (hn5)
  have hn7 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x) = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x) ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_real : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .real :=
    rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_complex : rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction.HoldsForAllExponents .complex :=
    rubi07_03_04Rule039QuadraticBinomialPowerTimesPowerOfLinearInArctanhReduction_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.conditions
        rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.body rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.result
        rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01) rfl
      (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, ⟨H6, H7⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, ⟨H6, H7⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => H6 (by linear_combination variableC * h)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents .real
    := rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01.HoldsForAllExponents
    .complex := rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReductionCopyFrom07_03_01_holds_of_laws InterpretationLaws.complex .complex .complex

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body
        rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or,
    Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = variableC,
      env "p" = p at *
  obtain ⟨hq1, Ho1, Ho2, H1, H2, H3, H4⟩ := hc
  obtain rfl : e = -(variableC ^ 2 * d) := by linear_combination hq1
  obtain ⟨H5, ⟨H6, H7⟩, H8⟩ := hF
  have hp1 := L.shift (v := d + (-(variableC ^ 2 * d)) * x ^ 2) (e := q + 1) (r := P.pow (d + (-(variableC ^ 2
      * d)) * x ^ 2) q * (d + (-(variableC ^ 2 * d)) * x ^ 2)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p * (a + b * I.fn .arctanh (variableC * x)⁻¹)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := d + (-(variableC ^ 2 * d))
      * x ^ 2) (e := q + 1 + -1) (r := P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := a + b * I.fn .arctanh (variableC * x)⁻¹) (e := p + 1 + -1) (r := P.pow (a + b
      * I.fn .arctanh (variableC * x)⁻¹) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : p + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho2 Ho2
      (by push_cast; linear_combination -h)
  have hn2 : b * variableC * d * (p + 1) ≠ 0 := by
    rw [show b * variableC * d * (p + 1) = b * variableC * d * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H3) (H4)) (H1)) (hn1)
  have hn3 : b * (p + 1) ≠ 0 := by
    rw [show b * (p + 1) = b * (p + 1) by ring]
    exact mul_ne_zero (H3) (hn1)
  refine ⟨⟨H5, ⟨H6, H7⟩, hp2.1⟩, ⟨⟨⟨⟨hp1.1, ⟨H6, H7⟩, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.arctanh ic H7 rfl⟩, ?_⟩
  have hn4 : x ≠ 0 := fun h => H6 (by linear_combination variableC * h)
  have hn5 : variableC * x - 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x - 1) * ((variableC * x + 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn6 : variableC * x + 1 ≠ 0 := fun h => (ic.arctanh_ne _ H7) (by
    rw [show 1 - (variableC * x)⁻¹ ^ 2 = (variableC * x + 1) * ((variableC * x - 1) / (variableC ^ 2
        * x ^ 2)) by (field_simp; ring), h, zero_mul])
  have hn7 : 1 + -(variableC * x)⁻¹ ^ 2 ≠ 0 := by
    rw [show 1 + -(variableC * x)⁻¹ ^ 2 = ((variableC * x - 1) * (variableC * x + 1)) / (variableC ^ 2
        * x ^ 2) by (field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (hn5) (hn6)) (mul_ne_zero (pow_ne_zero _ H4) (pow_ne_zero _ hn4))
  have hn8 : p + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize I.fn .arctanh (variableC * x)⁻¹ = X1 at *
  generalize P.pow (d + (-(variableC ^ 2 * d)) * x ^ 2) q = X2 at *
  generalize P.pow (a + b * X1) p = X3 at *
  generalize eD1 : 1 + -(variableC * x)⁻¹ ^ 2 = D1 at *
  generalize eD2 : p + 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .real :=
    rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_complex : rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.HoldsForAllExponents .complex :=
    rubi07_03_04Rule040QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi

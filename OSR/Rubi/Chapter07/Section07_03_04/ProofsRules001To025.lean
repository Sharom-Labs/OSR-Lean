module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules001To161
public import OSR.Toolkit.LinearCombination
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
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.body rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.result rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.integrals
  intro env gs t source
  have gE := gs _ (show rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions[0]! ∈ rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction])
  have gQ := gs _ (show rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions[1]! ∈ rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.conditions by simp [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction])
  norm_num [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE gQ
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  rcases hq : intValue? (env "q") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have hK : 0 < k := by exact_mod_cast (show 0 < (k:ℝ) by rwa [←eq])
  have shift : intValue? (env "q"+(-1))=some (k-1) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;ring)
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at h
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
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gQ.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    norm_num [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,shift] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,shift,hden,hc,qNZ] at h ⊢
    grind
  · have sr := slopes _ (show rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.integrals[0]! ∈ rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction.integrals by simp [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction])
    norm_num [rubi07_03_04Rule014QuadraticBinomialPowerTimesLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,shift] at sr ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have pSlope := (hasDerivAt_zpow (k) (env "d"+env "e"*t^2) (Or.inr (by omega))).comp t qSlope
    have ans := (((pSlope.const_mul ((env "b"))).mul_const ((2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹)).add ((((hasDerivAt_id' t).mul pSlope).mul aSlope).mul_const ((2*(env "q")+1)⁻¹))).add (sr.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev,inv_pow,neg_mul]
      ring
    · dsimp only [Pi.mul_apply, Function.comp_apply, id_eq] 
      simp only [add_sub_cancel_right, pow_one, one_mul]
      push_cast
      rw [←eq]
      have step := Toolkit.zpow_eq_zpow_sub_one_mul (env "d"+env "e"*t^2) k hK
      rw [step]
      simp only [mul_inv_rev, inv_pow, div_eq_mul_inv, neg_mul, mul_one, sub_self, zpow_zero] at *
      generalize (env "d"+env "e"*t^2)^(k-1) = P
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,den,hden,qNZ]
      ring

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals
  intro env gs t source
  have gE := gs _ (show rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[0]! ∈ rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gq := gs _ (show rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[1]! ∈ rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gq
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have kq : 0 < q := by exact_mod_cast (show (0:ℝ)<(q:ℝ) by rwa [←eq])
  have hq1 : intValue? (env "q" + (-1))=some (q-1) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;ring)
  have gp := gs _ (show rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[2]! ∈ rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hp,hq,hq1] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have kp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p-2) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hp,hp1,hp2] at h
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
  have hden : 2*env "q"+1≠0 := by linarith
  have qNZ := gq.ne'
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hp,hp1,hp2,hden,qNZ,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals[0]! ∈ rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals by simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
    have s2 := slopes _ (show rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals[1]! ∈ rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals by simp [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
    norm_num [rubi07_03_04Rule016QuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have qP := (hasDerivAt_zpow q ((env "d")+(env "e")*t^2) (Or.inr (by omega))).comp t qSlope
    have first := ((qP.const_mul ((env "b")*(env "p"))).mul aP1).mul_const (2*(env "c")*(env "q")*(2*(env "q")+1))⁻¹
    have second := (((hasDerivAt_id' t).mul qP).mul aP).mul_const (2*(env "q")+1)⁻¹
    have ans := ((first.add second).add (s1.const_mul (2*(env "d")*(env "q")*(2*(env "q")+1)⁻¹))).add (s2.const_mul (-(env "b")^2*(env "d")*(env "p")*((env "p")-1)*(2*(env "q")*(2*(env "q")+1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg] ; ring
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←ep]
      rw [show p + -2=p + -1 + -1 by ring]
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      have q1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "d")+(env "e")*t^2) q kq
      simp only [sub_eq_add_neg] at a1 a2 q1
      rw [a1,a2,q1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize ((env "d")+(env "e")*t^2)^(q + -1) = S
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,qNZ,hden]
      ring_nf

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10006
  description := "RUBI 7.3.1 #21"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:21" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#21"

/-- integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:29"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10008
  description := "RUBI 7.3.1 #29"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:29" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#29"

/-- integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:31"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10009
  description := "RUBI 7.3.1 #31"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:31" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#31"

/-- integration.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:35"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10010
  description := "RUBI 7.3.1 #35"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:35" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#35"

/-- integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15405
  description := "RUBI 7.3.1 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#36"

/-- integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19312
  description := "RUBI 7.3.1 #39"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:39" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#39"

/-- integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0),
    .gt (.var "m") (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 10107
  description := "RUBI 7.3.4 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:1" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#1"

/-- integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:11"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p"))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.var "d")) (.var "p")) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.int 2) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 2))))))]
  independent := ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .gt (.var "p") (.int 1),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10109
  description := "RUBI 7.3.4 #11"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:11" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#11"

/-- integration.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 10112
  description := "RUBI 7.3.4 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#15"

/-- integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15206
  description := "RUBI 7.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#16"

/-- integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.app1 .sech (.var "x"))))]
  substs := [("I1", (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .gt (.var "d") (.int 0),
    .ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0)]
  priority := 19637
  description := "RUBI 7.3.4 #19"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:19" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#19"

/-- integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "x") (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "d")) (.var "q")) (.pow (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1)) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.int 1)))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))]
  independent := ["a", "b", "c", "d", "e", "q"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)]
  priority := 10131
  description := "RUBI 7.3.4 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:9" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#9"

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

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion_holds_real_integer_exponents : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.conditions rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.result rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0, hf0]
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansion, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
    ring

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.conditions rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, i2, im1] at h
  rcases hk_p : intValue? (env "p") with _ | kp
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1] at h
  have h_m : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have h_p : env "p" = (kp : ℝ) := (intValue?_eq_some_iff _ _).1 hk_p
  have hkm : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_m] at h; exact_mod_cast h
  have hkp : 0 < kp := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, h_p] at h; exact_mod_cast h
  have heq : env "e" ^ 2 = env "c" ^ 2 * env "d" ^ 2 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.pow (.var "e") (.int 2)))) (.int 0)) (by simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, i2] at h; linear_combination -h
  have em1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [h_m]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body →
      env "f" ≠ 0 ∧ w ≠ 0 ∧ env "d" + env "e" * w ≠ 0 ∧ -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, FieldInterpretation.real, hk_m, hk_p, i2, im1, show km < 0 by omega, show ¬ kp < 0 by omega] at h
    first | tauto | (trace_state; sorry)
  obtain ⟨hf0, ht0, hde, -, -⟩ := hBody t hF.self_of_nhds
  have hd0 : env "d" ≠ 0 := by
    intro h0
    have he : env "e" = 0 := by
      have : env "e" ^ 2 = 0 := by rw [heq, h0]; ring
      exact pow_eq_zero_iff (by norm_num) |>.1 this
    apply hde; rw [h0, he]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | hi <;> subst hi <;> filter_upwards [hF] with w hw <;>
    · have hb := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1, show ¬ kp < 0 by omega] at hw ⊢
      first | tauto | (trace_state; sorry)
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hd0, hf0]
  · simp only [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals.map (·.1)) Φ "x" w) rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result) =
        fun w => 1 * (env "d")⁻¹ * Φ "I1" w + -1 * env "e" * (env "d" * env "f")⁻¹ * Φ "I2" w := by
      funext w; simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, eval, FieldInterpretation.real, hk_m, hk_p, em1, i2, im1]
    have hft : env "f" * t ≠ 0 := mul_ne_zero hf0 ht0
    rw [zpow_add_one₀ hft km]
    generalize (env "f" * t) ^ km = X
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ kp = P
    field_simp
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

theorem rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body →
      (-1 < env "c" * w ∧ env "c" * w < 1) ∧
        (k < 0 → env "a" + env "b" * Real.artanh (env "c" * w) ≠ 0) := by
    intro w h
    simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hb, hcz, hd, hp1, h.1.1, h.1.2]
    intro hk
    exact h.2 (by omega)
  · have ht := hD t hF.self_of_nhds
    set U := env "a" + env "b" * Real.artanh (env "c" * t) with hU
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (k + 1) *
          (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ := by
      funext w; simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body =
        U ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hU]
    rw [hfun, hE]
    have hz : U ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (ht.2 h)
      · exact Or.inr (by omega)
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem ht.1.1 ht.1.2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_zpow (k + 1) U hz).comp t hM).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hne : 1 - (env "c" * t) ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [ht.1.1, ht.1.2])).ne'
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by
      linear_combination t ^ 2 * hrel
    rw [hk1, hden]
    generalize U ^ k = P
    field_simp

theorem rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate.conditions rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate.body
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormNondegenerate.result
  exact rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body →
      w ≠ 0 ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) ∧
        (k < 0 → env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0) := by
    intro w h
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hb, hcz, hd, hp1, h.1,
      h.2.1.1, h.2.1.2]
    intro hk
    exact h.2.2 (by omega)
  · have ht := hD t hF.self_of_nhds
    have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht.1
    have hinv : (env "c" * t)⁻¹ = t⁻¹ * (env "c")⁻¹ := mul_inv_rev _ _
    have h1 : -1 < (env "c" * t)⁻¹ := by rw [hinv]; exact ht.2.1.1
    have h2 : (env "c" * t)⁻¹ < 1 := by rw [hinv]; exact ht.2.1.2
    set U := env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ with hU
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
          (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ := by
      funext w; simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body =
        U ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hU]
    rw [hfun, hE]
    have hz : U ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (by rw [hU, hinv]; exact ht.2.2 h)
      · exact Or.inr (by omega)
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).inv hct)).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_zpow (k + 1) U hz).comp t hM).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hy2 : ((env "c" * t)⁻¹) ^ 2 < 1 := by nlinarith [h1, h2]
    have hm : (env "c" * t) ^ 2 * ((env "c" * t)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
    have hgt : 1 < (env "c" * t) ^ 2 := by nlinarith [hm, hy2, sq_nonneg ((env "c" * t)⁻¹)]
    have hne : 1 - (env "c" * t) ^ 2 ≠ 0 := by linarith
    have hne' : 1 - ((env "c" * t)⁻¹) ^ 2 ≠ 0 := by linarith
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by
      linear_combination t ^ 2 * hrel
    rw [hk1, hden]
    generalize U ^ k = P
    have ht0 : t ≠ 0 := ht.1
    field_simp
    rw [show env "c" ^ 2 * t ^ 2 - 1 = -(1 - env "c" ^ 2 * t ^ 2) by ring, div_neg, neg_neg]

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.conditions rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.body
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.result
  exact rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hW : 2 * env "c" * env "q" * (2 * env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q"))
      (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hpos : 0 < env "q" := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨-, hcz⟩, hqz⟩, h2q⟩ := hW'
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hk : 0 < k := by rw [hq] at hpos; exact_mod_cast hpos
  have e1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e1' : intValue? (env "q" - 1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have e1'' : intValue? (-1 + env "q") = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, hb.1, hb.2]
    all_goals first | done | (intro h; exfalso; omega)
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkq, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz, hqz, h2q,
      hb.1, hb.2]
    all_goals first | done | (intro h; exfalso; omega)
  · simp only [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t))) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, e1, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "b" * (env "d" + env "e" * w ^ 2) ^ k *
            (2 * env "c" * env "q" * (2 * env "q" + 1))⁻¹ +
          w * (env "d" + env "e" * w ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * w)) *
            (2 * env "q" + 1)⁻¹ +
          2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹ * Φ "I1" w := by
      funext w; simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkq, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) := by
      simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hP := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t (Toolkit.hasDerivAt_real_even_quadratic (env "d") (env "e") t)
    have hA := (((Toolkit.hasDerivAt_artanh_of_mem hc1 hc2).comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
    refine ((((hP.const_mul (env "b")).mul_const _).add ((((hasDerivAt_id' t).mul hP).mul
      hA).mul_const _)).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    have hDk : (env "d" + env "e" * t ^ 2) ^ k =
        (env "d" + env "e" * t ^ 2) ^ (k - 1) * (env "d" + env "e" * t ^ 2) := by
      have := Toolkit.real_zpow_succ_of (env "d" + env "e" * t ^ 2) (k - 1) (Or.inr (by omega))
      rwa [sub_add_cancel] at this
    rw [hDk, ← hq]
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
    have hD := Toolkit.one_sub_sq_ne_zero_of_mem hc1 hc2
    have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rwa [mul_pow] at hD
    generalize (env "d" + env "e" * t ^ 2) ^ (k - 1) = P
    generalize Real.artanh (env "c" * t) = T
    rw [he]
    field_simp
    ring

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.conditions rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.body
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.result rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionNondegenerate.integrals
  exact rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have he : env "e" ≠ 0 := by
    have h := hc (.ne (.var "e") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hmpos : 0 < env "m" := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  have hm : env "m" = (j : ℝ) := (intValue?_eq_some_iff _ _).1 hkm
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hj : 0 < j := by rw [hm] at hmpos; exact_mod_cast hmpos
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hj0 : ¬ j < 0 := by omega
  have hj1 : ¬ j - 1 < 0 := by omega
  have hj1' : ¬ j < 1 := by omega
  have hk0 : ¬ k < 0 := by omega
  have em1 : intValue? (env "m" + -1) = some (j - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hm]; push_cast; ring)
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body →
      env "d" + env "e" * w ≠ 0 ∧ (-1 < env "c" * w ∧ env "c" * w < 1) := by
    intro w h
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one, hj0, hk0] at h
    tauto
  obtain ⟨hL0, hc1, hc2⟩ := hBody t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, hkp, hj1, hk0, hB.2.1, hB.2.2]
    · filter_upwards [hF] with w hw
      have hB := hBody w hw
      simp [Defined, eval, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, hj1, hk0, hB.1, hB.2.1, hB.2.2]
  · filter_upwards [hF] with w hw
    simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, he]
  · simp only [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, em1, hkp, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "f" * t) ^ (j - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k * (env "d" + env "e" * t)⁻¹) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, em1, hkp, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "f" * (env "e")⁻¹ * Φ "I1" w +
          -env "d" * env "f" * (env "e")⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body =
        (env "f" * t) ^ j * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
          (env "d" + env "e" * t)⁻¹ := by
      simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkm, hkp, Toolkit.intValue_real_neg_one]
    rw [hfun, hEF]
    refine ((hΦ1'.const_mul _).add (hΦ2'.const_mul _)).congr_deriv ?_
    have h1 : (env "f" * t) ^ j = (env "f" * t) ^ (j - 1) * (env "f" * t) := by
      have := Toolkit.real_zpow_add_natCast (env "f" * t) (j - 1) 1 (by omega)
      rwa [show j - 1 + ((1 : ℕ) : ℤ) = j by push_cast; ring, pow_one] at this
    rw [h1]
    generalize (env "f" * t) ^ (j - 1) = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
    field_simp
    ring

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.conditions rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.body
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.result rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.conditions
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.integrals
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hdpos : 0 < env "d" := by
    have h := hc (.gt (.var "d") (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : env "c" * Real.sqrt (env "d") ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.var "c") (.app2 .root (.var "d") (.int 2))) (.int 0))
      (by simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, hdpos.le] using h
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hk0, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs "x" "I1" t =
      Real.artanh (env "c" * t) := by
    simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, eval, FieldInterpretation.real]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simp [Defined, eval, FieldInterpretation.real, hw'.1, hw'.2]
    · filter_upwards with u
      simp [Defined, eval, FieldInterpretation.real, hkp, hk0]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hdpos.le, hW]
    · simp only [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            RealFunctions.sech (Real.artanh (env "c" * t))) (Real.artanh (env "c" * t)) := by
        convert hΦ using 1 <;> simp [substitutedValueAt, eval, FieldInterpretation.real, hkp]
      have h := (hΦ'.comp t (Section07_03.hasDerivAt_artanh_mul h1 h2)).const_mul
        (env "c" * Real.sqrt (env "d"))⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.integrals.map (·.1))
            rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.substs Φ "x" w) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.result) =
          fun w => (env "c" * Real.sqrt (env "d"))⁻¹ * Φ "I1" (Real.artanh (env "c" * w)) := by
        funext w
        simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate.body =
          (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k *
            (Real.sqrt (env "d" + env "e" * t ^ 2))⁻¹ := by
        simp [rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
      rw [hEF]
      have hmem : env "c" * t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨h1, h2⟩
      have hY : 0 < 1 - (env "c" * t) ^ 2 := by
        have : (env "c" * t) ^ 2 < 1 := by
          rw [sq_lt_one_iff_abs_lt_one, abs_lt]; exact ⟨h1, h2⟩
        linarith
      have hsech : RealFunctions.sech (Real.artanh (env "c" * t)) = Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [RealFunctions.sech, Real.cosh_artanh hmem]
        field_simp
      have hsq : Real.sqrt (env "d" + env "e" * t ^ 2) =
          Real.sqrt (env "d") * Real.sqrt (1 - (env "c" * t) ^ 2) := by
        rw [← Real.sqrt_mul hdpos.le, he']
        congr 1
        ring
      rw [hsech, hsq]
      have hs0 : Real.sqrt (1 - (env "c" * t) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hY).ne'
      have hs2 : Real.sqrt (1 - (env "c" * t) ^ 2) ^ 2 = 1 - (env "c" * t) ^ 2 :=
        Real.sq_sqrt hY.le
      have hcz : env "c" ≠ 0 := left_ne_zero_of_mul hW
      have hsd : Real.sqrt (env "d") ≠ 0 := right_ne_zero_of_mul hW
      have hD' : 1 - env "c" ^ 2 * t ^ 2 ≠ 0 := by rw [← mul_pow]; exact hY.ne'
      generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ k = R
      generalize Real.sqrt (1 - (env "c" * t) ^ 2) = s at hs0 hs2 ⊢
      rw [mul_pow] at hs2
      field_simp
      rw [hs2]

theorem rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.conditions
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.body rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.result rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.integrals
    rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionNondegenerate.substs
  exact rubi07_03_04Rule025PowerOfLinearInArctanhOverSqrtQuadraticBinomialSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals
  intro env hc t hF
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  have hqpos : 0 < env "q" := by
    have h := hc (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpgt : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hW : 2 * env "c" * env "q" * (2 * env "q" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q"))
      (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))
      (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hW' := hW
  simp only [mul_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, true_and] at hW'
  obtain ⟨⟨hcz, hq0⟩, hq1⟩ := hW'
  have he' : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination hrel
  rcases hkq : intValue? (env "q") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp] at h
  have hq : env "q" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkq
  have hp : env "p" = (l : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hk : 0 < k := by rw [hq] at hqpos; exact_mod_cast hqpos
  have hl : 1 < l := by
    have : (1 : ℝ) < l := hp ▸ hpgt
    exact_mod_cast this
  have hk0 : ¬ k < 0 := by omega
  have hk1 : ¬ k - 1 < 0 := by omega
  have hk1' : ¬ k < 1 := by omega
  have hl0 : ¬ l < 0 := by omega
  have hl1 : ¬ l - 1 < 0 := by omega
  have hl1' : ¬ l < 1 := by omega
  have hl2 : ¬ l - 2 < 0 := by omega
  have hl2' : ¬ l < 2 := by omega
  have eq1 : intValue? (env "q" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hq]; push_cast; ring)
  have ep1 : intValue? (env "p" + -1) = some (l - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have ep2 : intValue? (env "p" + -2) = some (l - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body →
      -1 < env "c" * w ∧ env "c" * w < 1 := by
    intro w h
    simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkq, hkp, hk0, hl0, Toolkit.intValue_real_two] at h
    tauto
  obtain ⟨h1, h2⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, FieldInterpretation.real, eq1, hkp, Toolkit.intValue_real_two, hk1, hl0, hB.1, hB.2]
    · filter_upwards [hF] with w hw
      have hB := hD w hw
      simp [Defined, eval, FieldInterpretation.real, eq1, ep2, Toolkit.intValue_real_two, hk1, hl2, hB.1, hB.2]
  · filter_upwards [hF] with w hw
    have hB := hD w hw
    simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkq, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hcz,
      hq0, hq1, hk0, hl1, hl0, hB.1, hB.2]
  · simp only [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨hΦ1, hΦ2⟩ := hΦ
    have hΦ1' : HasDerivAt (Φ "I1") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l) t := by
      convert hΦ1 using 1
      simp [eval, FieldInterpretation.real, eq1, hkp, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hΦ2' : HasDerivAt (Φ "I2") ((env "d" + env "e" * t ^ 2) ^ (k - 1) *
        (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2)) t := by
      convert hΦ2 using 1
      simp [eval, FieldInterpretation.real, eq1, ep2, Toolkit.intValue_real_two, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result) =
        fun w => env "b" * env "p" * (2 * env "c" * env "q" * (2 * env "q" + 1))⁻¹ *
              ((env "d" + env "e" * w ^ 2) ^ k *
                (env "a" + env "b" * Real.artanh (env "c" * w)) ^ (l - 1)) +
            w * (env "d" + env "e" * w ^ 2) ^ k *
              (env "a" + env "b" * Real.artanh (env "c" * w)) ^ l * (2 * env "q" + 1)⁻¹ +
            2 * env "d" * env "q" * (2 * env "q" + 1)⁻¹ * Φ "I1" w +
            -(env "b" ^ 2 * env "d" * env "p" * (env "p" - 1) *
              (2 * env "q" * (2 * env "q" + 1))⁻¹) * Φ "I2" w := by
      funext w
      simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, hkq, ep1, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      ring
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body =
        (env "d" + env "e" * t ^ 2) ^ k * (env "a" + env "b" * Real.artanh (env "c" * t)) ^ l := by
      simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkq, hkp, Toolkit.intValue_real_two]
    rw [hfun, hEF]
    have hA := ((Section07_03.hasDerivAt_artanh_mul h1 h2).const_mul (env "b")).const_add (env "a")
    have hDq := (hasDerivAt_zpow k _ (Or.inr hk.le)).comp t (hasDerivAt_real_const_add_const_mul_sq (env "d") (env "e") t)
    have hAl1 := (hasDerivAt_zpow (l - 1) _ (Or.inr (by omega))).comp t hA
    have hAl := (hasDerivAt_zpow l _ (Or.inr (by omega))).comp t hA
    refine ((((hDq.mul hAl1).const_mul _).add
      ((((hasDerivAt_id' t).mul hDq).mul hAl).mul_const _)).add (hΦ1'.const_mul _) |>.add
      (hΦ2'.const_mul _)).congr_deriv ?_
    simp only [Pi.mul_apply, Function.comp_apply]
    have eD : (env "d" + env "e" * t ^ 2) ^ k =
        (env "d" + env "e" * t ^ 2) ^ (k - 1) * (env "d" + env "e" * t ^ 2) := by
      have := Toolkit.real_zpow_add_natCast (env "d" + env "e" * t ^ 2) (k - 1) 1 (by omega)
      rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring, pow_one] at this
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
    rw [eA2, eD, eA, eA1]
    have hkr : ((k : ℤ) : ℝ) = env "q" := hq.symm
    have hlr : ((l : ℤ) : ℝ) = env "p" := hp.symm
    have hl1r : ((l - 1 : ℤ) : ℝ) = env "p" - 1 := by rw [hp]; push_cast; ring
    rw [hkr, hlr, hl1r]
    have hD' := Section07_03.one_sub_mul_sq_ne_zero h1 h2
    have hD'' : 1 - t ^ 2 * env "c" ^ 2 ≠ 0 := by rwa [mul_comm] at hD'
    generalize (env "d" + env "e" * t ^ 2) ^ (k - 1) = P
    generalize (env "a" + env "b" * Real.artanh (env "c" * t)) ^ (l - 2) = R
    generalize env "a" + env "b" * Real.artanh (env "c" * t) = T
    rw [he']
    field_simp
    ring

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate.conditions rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate.body
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate.result rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopyNondegenerate.integrals
  exact rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #25: splitting into two integrals. -/
theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.conditions
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.body rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.result
      rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + 1) = P.pow (f * t) m * (f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) (m + 1) = W2 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  rubi07_03_04Rule005XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.1 #35: closed form. -/
theorem rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbai : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hba.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hbai0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbai.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hba.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p * (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbai hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz2 : a + b * z1 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #36: closed form. -/
theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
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

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

/-- 7.3.1 #29: lowering `q` by 1. -/
theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, ho1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _)).mul_const _)).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.1 #21: splitting into two integrals. -/
theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 h1 h2 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W1 at *
  generalize P.pow (f * t) (m + (-1)) = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  generalize P.pow (f * t) m = W3 at *
  have hfa1 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : a + b * z1 = z3 at *
  generalize hz4 : d + e * t = z4 at *
  field_simp
  subst hz3 hz4
  grind

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

/-- 7.3.1 #31: splitting into two integrals. -/
theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨he1, ho1, hl1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x) ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + (-(c ^ 2 * d)) * x ^ 2) (q + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) (p + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2) hba.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hd3.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => d + (-(c ^ 2 * d)) * v ^ 2)
    hba.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _)).fun_add
    (h1.const_mul _)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * t)) p / (a + b * I.fn UnaryOperation.arctanh (c * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q /
    (d + (-(c ^ 2 * d)) * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbbi hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) (p + (-2)) = W2 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) (q + (-1)) = W3 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * t)) p = W4 at *
  generalize P.pow (d + (-(c ^ 2 * d)) * t ^ 2) q = W5 at *
  generalize I.fn UnaryOperation.arctanh (c * t) = z1 at *
  have hfa1 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  have hfa2 : 1 + (-(c * t) ^ 2) = 1 + (-(c ^ 2 * t ^ 2)) := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : 2 * q + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_complex : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_complex : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_real : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy_holds_real_integer_exponents : rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionListCopy, rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_04Rule001XPowerTimesPowerOfLinearInArctanhOverLinearExpansionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_complex : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_real : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy_holds_real_integer_exponents : rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy, rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule015QuadraticBinomialPowerTimesPowerOfLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm_holds_complex : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm_holds_real : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm, rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule021PowerOfLinearInArctanhOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_complex : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_real : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction_holds_real_integer_exponents : rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "q")) (.app2 .add (.app2 .mul (.int 2) (.var "q")) (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction, rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h1 := h (.gt (.var "q") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule013QuadraticBinomialPowerTimesLinearInArctanhReductionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.conditions rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.body rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.result rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H11) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x) = (a + I.fn .arctanh (variableC * x) * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨H10, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_real : rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .real := rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_complex : rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule011XPowerTimesLinearPowerTimesPowerOfLinearInArctanhRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.conditions rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.body rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.result rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = variableM, env "d" = d, env "e" = e, env "q" = q, env "a" = a,
      env "b" = b, env "c" = variableC, env "p" = p at *
  obtain ⟨⟨k1, rfl⟩, Hg1, ⟨k2, rfl⟩, -, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := d + e * x) (e := (k2 : 𝕜)) (r := (d + e
      * x) ^ k2) k2 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hn1 : a + I.fn .arctanh (variableC * x)⁻¹
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arctanh (variableC
      * x)⁻¹) (e := (k1 : 𝕜)) (r := (a + I.fn .arctanh (variableC * x)⁻¹
      * b) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a + b * I.fn .arctanh (variableC * x)⁻¹ = (a + I.fn .arctanh (variableC * x)⁻¹ * b) by ring, ])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨H10, H11⟩, hp2.1⟩, H8, hp1.1⟩, ?_⟩
  ring

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_real : rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .real := rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.real

theorem rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_complex : rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting.HoldsForAllExponents .complex := rubi07_03_04Rule012XPowerTimesLinearPowerTimesPowerOfLinearInArccothRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi


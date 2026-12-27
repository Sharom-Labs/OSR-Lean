module

public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

end OSR.Rubi

module

public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules083To096WithPowersOfLinearInArccothOrArctanh
import Mathlib.Analysis.SpecialFunctions.Sqrt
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

theorem rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction_holds_real_integer_exponents : rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.body rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.result rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals
  intro env gs t source
  have gE := gs _ (show rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[0]! ∈ rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gE
  have EE : env "e"=-((env "c")^2*env "d") := by linarith
  have gp := gs _ (show rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[1]! ∈ rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gp
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have kp : 0 < p := by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←ep])
  have hp1 : intValue? (env "p" + (-1))=some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have gm := gs _ (show rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions[2]! ∈ rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.conditions by simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
  norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at gm
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hm,hp,hp1] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have km : 1 < m := by exact_mod_cast (show (1:ℝ)<(m:ℝ) by rwa [←em])
  have hm1 : intValue? (env "m" + (-1))=some (m-1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m-2) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp,hp1,hm,hm1,hm2] at h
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
  have qpos (z:ℝ) (hz:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.body) : 0<env "d"+env "e"*z^2 := by
    norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp,hp1,hm,hm1,hm2,Real.sqrt_ne_zero] at hz
    grind
  have pos := qpos t source.self_of_nhds
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at pos
  have hr := (Real.sqrt_pos.mpr pos).ne'
  have sq := Real.sq_sqrt pos.le
  have mNZ : env "m"≠0 := by linarith
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp,hp1,hm,hm1,hm2,hd,hc,mNZ,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals[0]! ∈ rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals by simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
    have s2 := slopes _ (show rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals[1]! ∈ rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction.integrals by simp [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction])
    norm_num [rubi07_03_04Rule090XPowerTimesPowerOfLinearInArccothOverSqrtQuadraticBinomialReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hp,hp1,hm,hm1,hm2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have rt := (Real.hasDerivAt_sqrt pos.ne').comp t qSlope
    have w := (hasDerivAt_id' t).const_mul (env "f")
    have wP := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t w
    have first := ((((wP.const_mul (-(env "f"))).mul rt).mul aP).mul_const (((env "c")^2*(env "d")*(env "m"))⁻¹))
    have ans := (first.add (s1.const_mul ((env "b")*(env "f")*(env "p")*((env "c")*(env "m"))⁻¹))).add (s2.const_mul ((env "f")^2*((env "m")-1)*((env "c")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←ep,←em]
      rw [show m + -2=m + -1 + -1 by ring]
      have w1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have w2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      simp only [sub_eq_add_neg] at w1 w2
      rw [w1,w2]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p kp
      simp only [sub_eq_add_neg] at a1
      rw [a1]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1) = R
      generalize hS : Real.sqrt ((env "d")+(env "e")*t^2) = S at sq hr ⊢
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE] at sq
      rw [EE]
      field_simp [hc,ht,den,hr,hd,mNZ]
      ring_nf
      have hdNorm : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [hdNorm]
      ring_nf
      rw [sq]
      ring

end

end OSR.Rubi

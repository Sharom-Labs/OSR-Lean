module

public import OSR.Calculus
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules076To082OfXPowerAndQuadraticBinomialPowerByReduction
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

theorem rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction_holds_real_integer_exponents : rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.result rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals
  intro env gs t source
  have g0 := gs _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[0]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g0
  have g1 := gs _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[1]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g1
  have g2 := gs _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[2]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g2
  have g3 := gs _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions[3]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.conditions by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
  norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,Condition.Holds] at g3
  have EE : (env "e")=-((env "c")^2*(env "d")) := by linarith
  rcases hq : intValue? (env "q") with _ | q
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq] at hs
  have eq := (intValue?_eq_some_iff _ _).1 hq
  have hq1 : intValue? (env "q" + (1))=some (q+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [eq];push_cast;ring)
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hm,hq,hq1] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  have hm1 : intValue? (env "m" + (-1))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  have hm2 : intValue? (env "m" + (-2))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;ring)
  rcases hp : intValue? (env "p") with _ | p
  · have hs := source.self_of_nhds
    simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hp,hq,hq1,hm,hm1,hm2] at hs
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have hp1 : intValue? (env "p" + (-1))=some (p+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have hp2 : intValue? (env "p" + (-2))=some (p+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  have kq : q < -1 := by exact_mod_cast (show (q:ℝ) < -1 by rwa [←eq])
  have bm : 1 < m := by
    have H : (env "m") ≥ 2 := by
      have Q0 : (q:ℝ)≤ -2 := by exact_mod_cast (show q≤ -2 by omega)
      linarith
    have HH : (m:ℝ)>1 := by linarith
    exact_mod_cast HH
  have NZ : (env "m") ≠ 0 := by
    have v : (1:ℝ)<(m:ℝ) := by exact_mod_cast bm
    linarith
  have EQ : (env "q")=-((env "m")+2)/2 := by linarith
  have bp : 1 < p := by exact_mod_cast (show (1:ℝ)<(p:ℝ) by rwa [←ep])
  have point (z:ℝ) (h:Defined FieldInterpretation.real (Function.update env "x" z) rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.body) :
      env "c" ≠ 0 ∧ z ≠ 0 ∧ 1 + -((env "c")^2*z^2) ≠ 0 ∧
      HasDerivAt (fun y : ℝ => Real.artanh (y⁻¹*(env "c")⁻¹)) (env "c"/(1 + -((env "c")^2*z^2))) z := by
    norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at h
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
  have base : ((env "d")+(env "e")*t^2)≠0 := by
    have hs := source.self_of_nhds
    norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at hs
    grind
  have hd : (env "d")≠0 := by intro z;simp [EE,z] at base
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    simp only [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl <;> norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ <;> grind
  · filter_upwards [source] with z h
    obtain ⟨_,hz,dz,_⟩ := point z h
    norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hm,hm1,hm2,hp,hp1,hp2,NZ,hd,hc,hz,dz] at h ⊢ ; grind
  · have s1 := slopes _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals[0]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
    have s2 := slopes _ (show rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals[1]! ∈ rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction.integrals by simp [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction])
    norm_num [rubi07_03_04Rule078XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccothReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hq,hq1,hm,hm1,hm2,hp,hp1,hp2] at s1 s2 ⊢
    have aSlope := (angle.const_mul (env "b")).const_add (env "a")
    have qSlope := (((hasDerivAt_pow 2 t).const_mul (env "e")).const_add (env "d"))
    have wSlope := (hasDerivAt_id' t).const_mul (env "f")
    have aP := (hasDerivAt_zpow p ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have q1 := (hasDerivAt_zpow (q+1) ((env "d")+(env "e")*t^2) (Or.inl base)).comp t qSlope
    have w1 := (hasDerivAt_zpow (m-1) ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have w0 := (hasDerivAt_zpow m ((env "f")*t) (Or.inr (by omega))).comp t wSlope
    have aP1 := (hasDerivAt_zpow (p-1) ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (Or.inr (by omega))).comp t aSlope
    have first := (((w0.const_mul (-(env "b")*(env "p"))).mul q1).mul aP1).mul_const ((env "c")*(env "d")*(env "m")^2)⁻¹
    have second := (((w1.const_mul ((env "f"))).mul q1).mul aP).mul_const ((env "c")^2*(env "d")*(env "m"))⁻¹
    have ans := ((first.add second).add (s1.const_mul ((env "b")^2*(env "p")*((env "p")-1)*((env "m")^2)⁻¹))).add (s2.const_mul (-(env "f")^2*((env "m")-1)*((env "c")^2*(env "d")*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      simp only [mul_inv_rev, div_eq_mul_inv, inv_pow, neg_mul, sub_eq_add_neg]
    · dsimp only [Pi.mul_apply,Function.comp_apply,id_eq,Pi.neg_apply,Pi.inv_apply]
      simp only [pow_one,one_mul,div_eq_mul_inv,mul_inv_rev,sub_eq_add_neg, neg_mul]
      push_cast
      rw [←eq,←em,←ep]
      have wA := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) m (by omega)
      have wB := Toolkit.zpow_eq_zpow_sub_one_mul ((env "f")*t) (m-1) (by omega)
      have qA := zpow_add_one₀ base q
      simp only [sub_eq_add_neg] at wA wB
      rw [show m + -2 = m + -1 + -1 by ring,wA,wB,qA]
      generalize ((env "f")*t)^(m + -1 + -1) = U
      simp only [show q+1 + -1=q by ring]
      generalize ((env "d")+(env "e")*t^2)^q = V
      have a1 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) p (by omega)
      have a2 := Toolkit.zpow_eq_zpow_sub_one_mul ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹)) (p-1) (by omega)
      simp only [sub_eq_add_neg] at a1 a2
      rw [show p + -2 = p + -1 + -1 by ring,a1,a2]
      generalize ((env "a")+(env "b")*Real.artanh (t⁻¹*(env "c")⁻¹))^(p + -1 + -1) = R
      generalize Real.artanh (t⁻¹*(env "c")⁻¹) = A
      rw [EE]
      field_simp [hc,ht,den,NZ,hd]
      rw [EQ]
      ring_nf
      have D : 1-t^2*(env "c")^2 ≠ 0 := by convert den using 1;ring
      field_simp [D]
      ring

end

end OSR.Rubi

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

end OSR.Rubi

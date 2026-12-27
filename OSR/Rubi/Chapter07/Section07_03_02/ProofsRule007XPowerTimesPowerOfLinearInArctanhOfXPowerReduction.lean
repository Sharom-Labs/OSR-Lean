module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem Section07_03_02.p_eq_pos_int_of_arctanh_weighted_parts_conditions (env : String → ℝ) (g : ∀ c ∈ rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions[0]! ∈ rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions by simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction])
  have gp := g _ (show rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions[1]! ∈ rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions by simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction])
  norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_real_integer_exponents : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.body rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.result rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := Section07_03_02.p_eq_pos_int_of_arctanh_weighted_parts_conditions env guards
  have hP := (intValue?_eq_some_iff _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hm0] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions[4]! ∈ rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions by simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction])
  simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n))
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have lo : -1 < env "c"*t^n := by tauto
      have hi : env "c"*t^n < 1 := by tauto
      intro eq
      nlinarith [mul_pos (by linarith : 0<1+env "c"*t^n) (by linarith : 0<1-env "c"*t^n)]
    ·
      have dd := (Toolkit.hasDerivAt_artanh_of_mem (x := env "c"*t^n) (by tauto) (by tauto)).comp t (Toolkit.hasDerivAt_const_mul_zpow n dn)
      apply dd.congr_deriv
      ring
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.integrals[0]!) (by simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction])
    norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_zpow_of_affine_comp (env "a") (env "b") p hp ang

    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction,Defined,eval,FieldInterpretation.real,hm0,hn,hP] at h
      tauto
    have dw : HasDerivAt (fun z : ℝ => z^(m+1)) (((m:ℝ)+1)*t^m) t := by
      convert hasDerivAt_zpow (m+1) t (by by_cases z:t=0;exact Or.inr (by by_contra! h; exact dmt (by omega) z);exact Or.inl z) using 1
      push_cast
      simp
    apply (((dw.mul angle).mul_const (env "m"+1)⁻¹).add (sr.const_mul (env "b"*env "c"*env "n"*env "p"*(env "m"+1)⁻¹)).neg).congr_deriv
    rw [en,ep,em]
    simp only [div_eq_mul_inv, mul_pow, sub_eq_add_neg, neg_mul] at *
    have h := Toolkit.zpow_mul_int_mul_zpow_sub_one t m n dmt dn
    field_simp [nonzero']
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh (env "c"*t^n))^(p-1)*h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #7: lowering `p` by 1. -/
theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.conditions
      rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.body rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.result
      rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * P.pow x n)) (p + (-1)) :=
    hbd.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh (c * P.pow v n)) hbd.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
    ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _)).const_mul _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p / (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbd0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbd0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (m + n) = P.pow t m * P.pow t n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hp4 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hbd hbci hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7) ^ 2) = 1 + (-(c ^ 2 * W7 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz4
  grind

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_real : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

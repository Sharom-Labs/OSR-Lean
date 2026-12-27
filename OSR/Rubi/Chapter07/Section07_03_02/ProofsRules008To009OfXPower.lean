module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- The guarded parameter is a positive integer in the source semantics. -/
theorem Section07_03_02.p_eq_pos_int_of_arccoth_weighted_parts_conditions (env : String → ℝ) (g : ∀ c ∈ rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions, c.Holds .real env) :
    ∃ p : ℤ, 0<p ∧ env "p" = (p:ℝ) := by
  have gi := g _ (show rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions[0]! ∈ rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions by simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction])
  have gp := g _ (show rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions[1]! ∈ rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions by simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction])
  norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at gi gp
  obtain ⟨p,hp⟩ := gi
  have e := (intValue?_eq_some_iff _ _).1 hp
  exact ⟨p,by exact_mod_cast (show (0:ℝ)<(p:ℝ) by rwa [←e]),e⟩

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_real_integer_exponents : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.body rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.result rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.integrals
  intro env guards t source
  obtain ⟨p,hp,ep⟩ := Section07_03_02.p_eq_pos_int_of_arccoth_weighted_parts_conditions env guards
  have hP := (intValue?_eq_some_iff _ p).2 ep
  have hm : intValue? (env "p" + -1) = some (p-1) := (intValue?_eq_some_iff _ _).2 (by rw [ep];push_cast;ring)
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  rcases hm0 : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hm0] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm0
  have hM : intValue? (env "m" + 1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em];push_cast;rfl)
  have hS : intValue? (env "m" + env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en];push_cast;rfl)
  have mne := guards _ (show rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions[4]! ∈ rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions by simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction])
  simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at mne
  have nonzero : env "m" + 1 ≠ 0 := by intro h; apply mne;linarith
  have nonzero' : (m:ℝ) + 1 ≠ 0 := by rwa [← em]
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.body) :
      (n<0 → t≠0) ∧ 1 + -((env "c")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt (fun z => Real.artanh (env "c"*z^n)⁻¹)
        ((env "c"*((n:ℝ)*t^(n-1))) / (1 - (env "c"*t^n)^2)) t := by
    norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm0] at h
    have dn : n<0 → t≠0 := by tauto
    refine ⟨dn,?_,?_⟩
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      have q := (Toolkit.hasDerivAt_artanh_inv_and_ne_zero (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).1
      convert q using 1;ring
    ·
      have nz : env "c" * t^n ≠ 0 := by simp; tauto
      exact (Toolkit.hasDerivAt_artanh_inv_and_ne_zero (Toolkit.hasDerivAt_const_mul_zpow n dn) nz (by simpa only [mul_inv_rev] using (show -1<(t^n)⁻¹*(env "c")⁻¹ by tauto)) (by simpa only [mul_inv_rev] using (show (t^n)⁻¹*(env "c")⁻¹<1 by tauto))).2
  obtain ⟨dn,den,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS] at h ⊢
    grind
  · have sr := slopes (rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.integrals[0]!) (by simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction])
    norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,hP,hm,h2,hm0,hM,hS,Toolkit.real_zpow_two_mul] at sr ⊢
    have angle := Toolkit.hasDerivAt_zpow_of_affine_comp (env "a") (env "b") p hp ang
    simp only [mul_inv_rev] at angle
    have dmt : m<0 → t≠0 := by
      have h := source.self_of_nhds
      norm_num [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction,Defined,eval,FieldInterpretation.real,hm0,hn,hP] at h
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
    linear_combination (norm := ring_nf) (env "b")*(env "c")*(p:ℝ)*(env "a" + env "b"*Real.artanh ((t^n)⁻¹*(env "c")⁻¹))^(p-1)*(1 + -((env "c")^2*(t^n)^2))⁻¹*h

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #8: lowering `p` by 1. -/
theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.conditions
      rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.body rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.result
      rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, -, -, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + n) :=
    (hba.and hbb).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * P.pow x n)⁻¹)) (p + (-1)) :=
    hbe.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbe, hbdi] with x hba hbb hbc hbd hbe hbdi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbe0 := K.ne_zero _ _ hbe
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd4.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * P.pow v n)⁻¹))
    hbe.self_of_nhds (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹) (ic.hasDerivAt_arctanh _ hbd.self_of_nhds)
    (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).fun_inv (by grind))).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p / (a + b * I.fn UnaryOperation.arctanh
    ((c * P.pow t n)⁻¹)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbe0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbe0)).symm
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
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) (p + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + n) = W4 at *
  generalize P.pow t (2 * n) = W5 at *
  generalize P.pow t m = W6 at *
  generalize P.pow t n = W7 at *
  have hfa1 : 1 + (-(c * W7)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W7 ^ 2))) * (-((c * W7) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W7 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W7 ^ 2)) = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz7
  grind

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_real : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.HoldsForAllExponents .real :=
  rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.x rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.conditions rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.body rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.result
      rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.integrals rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution))))
    (.var rfl) (by decide))

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .real :=
  rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

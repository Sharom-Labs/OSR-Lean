module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real_integer_exponents : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.Holds .real := by
  apply Toolkit.rewriting_holds_of_equal_values
  intro env _ w
  exact Toolkit.equalValuesWhereDefined_productExpression _ _ _ (Toolkit.equalValuesWhereDefined_powerExpression _ _ _ (Toolkit.equalValuesWhereDefined_sumExpression _ _ _ (Toolkit.equalValuesWhereDefined_productExpression _ _ _ (Section07_03.equalValuesWhereDefined_arctanh _ _))))

end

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
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem Section07_03_02.intCast_mul_scaled_zpow_mul_zpow_sub_one (d t : ℝ) (m n : ℤ) (hd : d ≠ 0) (hm : m<0 → t≠0) (hn : n<0 → t≠0) :
    (n:ℝ)*(d*t)^(m+1)*t^(n-1) = (n:ℝ)*d*(d^n)⁻¹*(d*t)^(m+n) := by
  by_cases ht : t = 0
  · subst t
    have hm' : 0 ≤ m := by by_contra! h; exact hm h rfl
    have hn' : 0 ≤ n := by by_contra! h; exact hn h rfl
    rcases eq_or_ne n 0 with rfl | h
    · simp
    · simp [zero_zpow _ (show m+1 ≠ 0 by omega), zero_zpow _ (show m+n ≠ 0 by omega)]
  · rw [mul_zpow, mul_zpow, zpow_add₀ hd m 1, zpow_add₀ hd m n, zpow_one]
    have he := (zpow_add₀ ht (m+1) (n-1)).symm
    rw [show m+1+(n-1)=m+n by omega] at he
    have hdn := zpow_ne_zero n hd
    rw [← he]
    field_simp [hdn]

theorem Section07_03_02.hasDerivAt_artanh_inv_comp {q t : ℝ} {u : ℝ → ℝ} {v : ℝ} (h : HasDerivAt u v t)
    (hq : u t = q) (nz : q≠0) (lo : -1<q⁻¹) (hi : q⁻¹<1) :
    HasDerivAt (fun x => Real.artanh (u x)⁻¹) ((1-q^2)⁻¹*v) t := by
  subst q
  apply ((RealDerivatives.hasStrictDerivAt_artanh lo hi).hasDerivAt.comp t (h.inv nz)).congr_deriv
  have h1 := one_sub_sq_ne_zero_of_abs_ne_one (Or.inr ⟨lo,hi⟩)
  have h2 := one_sub_sq_ne_zero_of_abs_ne_one (q:=(u t)⁻¹) (Or.inl ⟨lo,hi⟩)
  have flip : -1+(u t)^2 ≠ 0 := by intro hh; apply h1; linarith
  field_simp [nz, h1, h2]
  ring_nf
  field_simp [flip]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 10030
  description := "RUBI 7.3.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:15" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#15"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.body (leftSummandOrSelf rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.result) (rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.integrals[0]!).2
    (leftFactorOfRightSummandOrOne rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at h
  have gn := hc _ (show rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.conditions[0]! ∈ rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq_some_iff _ _).mp hm
  have en := (intValue?_eq_some_iff _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gd := hc _ (show rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.conditions[2]! ∈ rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate])
  ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im, Condition.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [Toolkit.real_zpow_two_mul]
    have hh := one_sub_sq_ne_zero_of_abs_ne_one (q:=env "c"*w^n) (Or.inl (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hAt := (RealDerivatives.hasStrictDerivAt_artanh (by tauto : -1<env "c"*t^n) (by tauto : env "c"*t^n<1)).hasDerivAt.comp t hx
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := Section07_03_02.intCast_mul_scaled_zpow_mul_zpow_sub_one (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← Toolkit.real_zpow_two_mul]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 14212
  description := "RUBI 7.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body (leftSummandOrSelf rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result) (rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.integrals[0]!).2
    (leftFactorOfRightSummandOrOne rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at h
  have gn := hc _ (show rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions[0]! ∈ rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq_some_iff _ _).mp hm
  have en := (intValue?_eq_some_iff _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gd := hc _ (show rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions[2]! ∈ rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate])
  ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im, Condition.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [Toolkit.real_zpow_two_mul]
    have hh := one_sub_sq_ne_zero_of_abs_ne_one (q:=env "c"*w^n) (Or.inr (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hnz : env "c"*t^n ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
    have hh : -1<(env "c"*t^n)⁻¹ ∧ (env "c"*t^n)⁻¹<1 := by simp only [mul_inv_rev]; tauto
    have hAt := Section07_03_02.hasDerivAt_artanh_inv_comp hx rfl hnz hh.1 hh.2
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, mul_inv_rev, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := Section07_03_02.intCast_mul_scaled_zpow_mul_zpow_sub_one (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← Toolkit.real_zpow_two_mul]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:172"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19634
  description := "RUBI 7.3.1 #172"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:172" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#172"

/-- integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19379
  description := "RUBI 7.3.1 #173"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:173" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#173"

/-- integration.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")))
  result := (.var "I1")
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n"))) (.pow (.var "c") (.int (-1)))) (.int (-1)))))) (.var "p"))))]
  independent := ["a", "b", "c", "m", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 1),
    .int (.var "n"),
    .gt (.int 0) (.var "n"),
    .ne (.var "c") (.int 0)]
  priority := 14016
  description := "RUBI 7.3.2 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:13" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#13"

/-- integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:5"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19313
  description := "RUBI 7.3.2 #5"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:5" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#5"

/-- integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.var "x") (.int (-1)))))]
  substs := [("I1", (.pow (.var "x") (.var "n")))]
  independent := ["a", "b", "c", "n", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .ne (.var "n") (.int 0)]
  priority := 19057
  description := "RUBI 7.3.2 #6"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:6" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#6"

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

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body →
      (n < 0 → w ≠ 0) ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one, hk0] at h
    tauto
  obtain ⟨-, ⟨h1, h2⟩, ht0⟩ := hD t hF.self_of_nhds
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n), (-1 < env "c" * u ∧ env "c" * u < 1) ∧ u ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hlin.tendsto.eventually (isOpen_Iio.mem_nhds h2), eventually_ne_nhds htn] with u hu hv hw
    exact ⟨⟨hu, hv⟩, hw⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs "x" "I1" t = t ^ n := by
    simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, eval, FieldInterpretation.real, hkn]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using hw'.1
    · rw [hsub]
      filter_upwards [hnear] with u hu
      simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hk0, hu.1.1, hu.1.2, hu.2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t ^ n)) ^ k * (t ^ n)⁻¹) (t ^ n) := by
        simpa [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, hkp, Toolkit.intValue_real_neg_one]
          using hΦ
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals.map (·.1))
            rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs Φ "x" w) rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one]
      rw [zpow_sub_one₀ ht0]
      rw [hn] at hne ⊢
      field_simp

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.result rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.substs
  exact rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs
  intro env hc t hF
  have hne : env "n" ≠ 0 := by
    have h := hc (.ne (.var "n") (.int 0)) (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hpos : 0 < env "p" := by
    have h := hc (.gt (.var "p") (.int 0)) (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk : 0 < k := by rw [hp] at hpos; exact_mod_cast hpos
  have hk0 : ¬ k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body →
      (n < 0 → w ≠ 0) ∧ env "c" * w ^ n ≠ 0 ∧
        (-1 < (env "c" * w ^ n)⁻¹ ∧ (env "c" * w ^ n)⁻¹ < 1) ∧ w ≠ 0 := by
    intro w h
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one, hk0, mul_inv_rev] at h
    simp only [ne_eq, mul_eq_zero, not_or, mul_inv_rev]
    tauto
  obtain ⟨-, hct, ⟨h1, h2⟩, ht0⟩ := hD t hF.self_of_nhds
  have htn : t ^ n ≠ 0 := zpow_ne_zero n ht0
  have hinv : ContinuousAt (fun u : ℝ => (env "c" * u)⁻¹) (t ^ n) :=
    (continuousAt_const.mul continuousAt_id).inv₀ hct
  have hlin : ContinuousAt (fun u : ℝ => env "c" * u) (t ^ n) := by fun_prop
  have hnear : ∀ᶠ u : ℝ in 𝓝 (t ^ n), env "c" * u ≠ 0 ∧
      (-1 < (env "c" * u)⁻¹ ∧ (env "c" * u)⁻¹ < 1) ∧ u ≠ 0 := by
    filter_upwards [hlin.tendsto.eventually (eventually_ne_nhds hct),
      hinv.tendsto.eventually (isOpen_Ioi.mem_nhds h1),
      hinv.tendsto.eventually (isOpen_Iio.mem_nhds h2), eventually_ne_nhds htn] with u h0 hu hv hw
    exact ⟨h0, ⟨hu, hv⟩, hw⟩
  have hsub : substitutedValueAt FieldInterpretation.real env rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs "x" "I1" t = t ^ n := by
    simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, substitutedValueAt, eval, FieldInterpretation.real, hkn]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hF] with w hw
      intro g hg
      simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.lookup_cons, beq_self_eq_true,
        Option.some.injEq] at hg
      subst g
      have hw' := hD w hw
      simpa [Defined, eval, FieldInterpretation.real, hkn] using hw'.1
    · rw [hsub]
      filter_upwards [hnear] with u hu
      have hu0 := hu.1
      simp only [ne_eq, mul_eq_zero, not_or] at hu0
      have hu1 := hu.2.1.1
      have hu2 := hu.2.1.2
      rw [mul_inv_rev] at hu1 hu2
      simp [Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, hk0, hu0.1, hu0.2, hu1, hu2]
  · intro Φ hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards with w
      simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, assignmentWithSubstitutedIntegralValues, Toolkit.intValue_real_neg_one, hne]
    · simp only [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
      have hΦ' : HasDerivAt (Φ "I1")
          ((env "a" + env "b" * Real.artanh (env "c" * t ^ n)⁻¹) ^ k * (t ^ n)⁻¹) (t ^ n) := by
        convert hΦ using 1 <;>
        simp [substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, hkp, Toolkit.intValue_real_neg_one,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
      have hG : HasDerivAt (fun w : ℝ => w ^ n) ((n : ℝ) * t ^ (n - 1)) t :=
        hasDerivAt_zpow n t (Or.inl ht0)
      have h := (hΦ'.comp t hG).const_mul (env "n")⁻¹
      have hfun : (fun w => eval FieldInterpretation.real
          (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env (rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals.map (·.1))
            rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs Φ "x" w) rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result) =
          fun w => (env "n")⁻¹ * Φ "I1" (w ^ n) := by
        funext w
        simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, assignmentWithSubstitutedIntegralValues, substitutedValueAt, List.lookup, eval, FieldInterpretation.real, hkn, Toolkit.intValue_real_neg_one]
      rw [hfun]
      apply h.congr_deriv
      simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, hkn, Toolkit.intValue_real_neg_one, -mul_eq_mul_left_iff,
        -mul_eq_mul_right_iff]
      rw [zpow_sub_one₀ ht0]
      rw [hn] at hne ⊢
      field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.Holds .real := by
  show SubstitutionHolds FieldInterpretation.real "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.conditions
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.result rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.integrals
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.substs
  exact rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.conditions rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals
  intro env hc t hF
  have hcz : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hneg : env "n" < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  have hpos : 1 < env "p" := by
    have h := hc (.gt (.var "p") (.int 1)) (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real] using h
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm] at h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp] at h
  rcases hkn : intValue? (env "n") with _ | n
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have hn : env "n" = (n : ℝ) := (intValue?_eq_some_iff _ _).1 hkn
  have hk0 : ¬ k < 0 := by
    have : (1 : ℝ) < k := hp ▸ hpos
    have : (1 : ℤ) < k := by exact_mod_cast this
    omega
  have hn0 : n < 0 := by rw [hn] at hneg; exact_mod_cast hneg
  have ivn : intValue? (-env "n") = some (-n) := (intValue?_eq_some_iff _ _).2 (by rw [hn]; push_cast; ring)
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body →
      (m < 0 → w ≠ 0) ∧ w ≠ 0 ∧ (-1 < env "c" * w ^ n ∧ env "c" * w ^ n < 1) := by
    intro w h
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkp, hkn, hk0, hn0] at h
    tauto
  have hEq : ∀ w, eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body =
      eval FieldInterpretation.real (Function.update env "x" w) (rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.head!.2) := by
    intro w
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, FieldInterpretation.real, hkm, hkp, hkn, ivn, Toolkit.intValue_real_neg_one]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hB := (hD w hw).2
    have hx : w ^ (-n) * (env "c")⁻¹ ≠ 0 := by
      have := zpow_ne_zero (-n) hB.1
      exact mul_ne_zero this (inv_ne_zero hcz)
    simp [Defined, eval, FieldInterpretation.real, hkm, hkp, ivn, Toolkit.intValue_real_neg_one, hk0, hB.2.1, hB.2.2,
      hB.1, hcz, zpow_ne_zero n hB.1]
  · filter_upwards with w
    simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, Defined]
  · simp only [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result) = Φ "I1" := by
      funext w
      simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, eval, assignmentWithIntegralValues]
    rw [hfun]
    convert hΦ using 1
    simpa [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate] using hEq t

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.1 #172: rewriting as another integral. -/
theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.3.1 #173: rewriting as another integral. -/
theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.result
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.integrals rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.2 #5: rewriting as another integral. -/
theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.result
      rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.integrals rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh (c * x) :=
    ((hasDerivAt_id' (P.pow t n)).const_mul _).continuousAt.eventually
      (ic.arctanh_nhds _ hbb.self_of_nhds)
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh (c * x)) p :=
    (((hasDerivAt_fun_comp (f := fun x => c * x) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
      ((hasDerivAt_id' (P.pow t n)).const_mul _)).const_mul _).const_add _).continuousAt.eventually
      (K.defined_nhds _ _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds ((al.ne_zero _ _ hba.self_of_nhds) : P.pow t n ≠ 0))
      fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2) ^ 2) = 1 + (-(c ^ 2 * W2 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.3.2 #6: rewriting as another integral. -/
theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.conditions
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.body rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.result
      rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.integrals rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hu1 : ∀ᶠ x in 𝓝 (P.pow t n), ¬c = 0 ∧ ¬x = 0 ∨ P.powDefined (c * x) (-1) :=
    Filter.Eventually.mono (Filter.Eventually.and (Filter.Eventually.of_forall fun _ => hbba0)
      (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0))) fun _ hw => Or.inl hw
  have hu2 : ∀ᶠ x in 𝓝 (P.pow t n), I.fnDefined UnaryOperation.arctanh ((c * x)⁻¹) :=
    (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind)).continuousAt.eventually
      (ic.arctanh_nhds _ hbc.self_of_nhds)
  have hu3 : ∀ᶠ x in 𝓝 (P.pow t n), P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) p :=
    (((hasDerivAt_fun_comp (f := fun x => (c * x)⁻¹) (ic.hasDerivAt_arctanh _ hbc.self_of_nhds)
      (((hasDerivAt_id' (P.pow t n)).const_mul _).fun_inv (by grind))).const_mul _).const_add
      _).continuousAt.eventually
      (K.defined_nhds _ _ hbd.self_of_nhds)
  have hu4 : ∀ᶠ x in 𝓝 (P.pow t n), ¬x = 0 ∨ P.powDefined x (-1) :=
    Filter.Eventually.mono (isOpen_ne.mem_nhds (hbbb0 : P.pow t n ≠ 0)) fun _ hw => Or.inl hw
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((hasDerivAt_fun_comp (f := fun v => P.pow v n) h1 (K.hasDerivAt_comp_div (f := fun v => v)
    hba.self_of_nhds (hasDerivAt_id' t))).const_mul _).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  clear hu1 hu2 hu3 hu4 hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(c * W2)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W2 ^ 2))) * (-((c * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W2 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(c ^ 2 * W2 ^ 2)) = zW at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real

theorem rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.3.2 #13: rewriting as another integral. -/
theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.conditions
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.body rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.result
      rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : ((P.pow x (n))⁻¹ * (c)⁻¹)⁻¹ = (c * P.pow x (n)) := by
    rw [mul_inv, inv_inv, inv_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬(P.pow x (n))⁻¹ = 0 ∧ ¬(c)⁻¹ = 0 ∨ P.powDefined ((P.pow x n)⁻¹ * c⁻¹)
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbci] with x hba hbb hbc hbd hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbd0 := K.ne_zero _ _ hbd
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  rfl

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_complex : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 7.3.2 #15: rewriting as another integral. -/
theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.conditions
      rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.body rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.result
      rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbci, hbi] with x hba hbb hbc hbci hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => c * P.pow v n)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) ((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _)).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbci hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5) ^ 2) = 1 + (-(c ^ 2 * W5 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_real : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_complex : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.2 #16: rewriting as another integral. -/
theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions
      rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result
      rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (ic.hasDerivAt_arctanh _ hbd.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W5 ^ 2))) * (-((c * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W5 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_complex : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex :=
  rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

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

theorem rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_complex : rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction.HoldsForAllExponents .complex :=
  rubi07_03_02Rule007XPowerTimesPowerOfLinearInArctanhOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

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

theorem rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_complex : rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction.HoldsForAllExponents .complex :=
  rubi07_03_02Rule008XPowerTimesPowerOfLinearInArccothOfXPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex

/-- 7.3.2 #16: rewriting as another integral. -/
theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result
      rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hr1 (x : 𝕜) : P.pow x (-n) = (P.pow x (n))⁻¹ := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, n = k := hcs.2.2.1.imp fun k hk => (I.toInt?_eq _ _).1 hk
    rw [hk, show -(k : 𝕜) = ((-k : ℤ) : 𝕜) by push_cast; ring, K.pow_int, K.pow_int, zpow_neg]
  simp only [hr1] at hF ⊢
  have hr2 (x : 𝕜) : (c * P.pow x (n))⁻¹ = ((P.pow x (n))⁻¹ * (c)⁻¹) := by
    rw [mul_inv]; ring
  simp only [hr2] at hF ⊢
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2) = 0 ∨ P.powDefined
    (1 + (-((P.pow x n)⁻¹ * c⁻¹) ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (-n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (-1) (0) (0) (-n) h h (by push_cast; ring)).1
  have hg1 : ¬c = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  ring

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .complex :=
  rubi07_03_02Rule016XPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- rubi732r19Old: rewriting as the same integral. -/
theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.conditions
      rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.body rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.result
      rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_real : rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_complex : rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- rubi732r20Old: rewriting as the same integral. -/
theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.conditions
      rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.body rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.result
      rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_real : rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_complex : rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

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

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution .complex :=
  rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.x rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.conditions rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.body rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.result
      rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.integrals rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 6) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)
    (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)
    (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .real :=
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution .complex :=
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real_integer_exponents : rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate) rfl []
    (by simp [rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate]) (by simp)
    rubi07_03_02Rule015XPowerTimesPowerOfLinearInArctanhOfXPowerRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_complex : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy, rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_real : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy, rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy_holds_real_integer_exponents : rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy, rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule019XPowerTimesLinearInArctanhOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_complex : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real_integer_exponents : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution_holds_complex : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution_holds_real : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution_holds_real_integer_exponents : rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitution, rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule005PowerOfLinearInArctanhOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_complex : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_complex

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_real : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real

theorem OSR.Rubi.rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution_holds_real_integer_exponents : rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate) rfl []
    (by simp [rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitution, rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate]) (by simp)
    rubi07_03_02Rule006PowerOfLinearInArccothOfXPowerOverXSubstitutionCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_3.Stated
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.ArctanhParts
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.CutResultSeveral
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.LogarithmSlopes
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.ReductionTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section .3.3: integration by parts with a logarithm in the result, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule1_listRule9Section7_3_1_v2fractional_real : CRule.HoldsFX rule1_listRule9Section7_3_1.heads rule1_listRule9Section7_3_1 .real :=
  ⟨by simp [Supported, rule1_listRule9Section7_3_1.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule1_listRule9Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have hs : 0 < 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : -1 < env "c" * t := hT.1
        have h6 : 0 < 1 + env "c" * t := by linarith
        positivity
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : env "c" * t < 1 := hT.2
        have h6 : 0 < 1 - env "c" * t := by linarith
        positivity
    have dl : HasDerivAt (fun v => (Interp.real.withExt E).ln (2 * (1 + env "e" * v * (env "d")⁻¹)⁻¹)) _ t :=
      ((Real.hasDerivAt_log hs.ne').comp t (slope_two_over d0 u0).2).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    have hl : (Interp.real.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hs
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rule1_listRule9Section7_3_1_v2fractional_complex : CRule.HoldsFX rule1_listRule9Section7_3_1.heads rule1_listRule9Section7_3_1 .complex :=
  ⟨by simp [Supported, rule1_listRule9Section7_3_1.heads], fun E _ => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule1_listRule9Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem hT.1
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem hT.2
    have dl := (LogOn.offCut E).slope (slope_two_over d0 u0) hs
    have hl := lnDefined_offCut E hs
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rule1_listRule1_v2fractional_real : CRule.HoldsFX rule1_listRule1.heads rule1_listRule1 .real :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule1_listRule1] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have hs : 0 < 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : -1 < env "c" * t := hT.1
        have h6 : 0 < 1 + env "c" * t := by linarith
        positivity
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        have h5 : env "c" * t < 1 := hT.2
        have h6 : 0 < 1 - env "c" * t := by linarith
        positivity
    have dl : HasDerivAt (fun v => (Interp.real.withExt E).ln (2 * (1 + env "e" * v * (env "d")⁻¹)⁻¹)) _ t :=
      ((Real.hasDerivAt_log hs.ne').comp t (slope_two_over d0 u0).2).congr_deriv (by
        rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul])
    have hl : (Interp.real.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := hs
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

theorem rule1_listRule1_v2fractional_complex : CRule.HoldsFX rule1_listRule1.heads rule1_listRule1 .complex :=
  ⟨by simp [Supported, rule1_listRule1.heads], fun E _ => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule1_listRule1] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have hs : 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹ ∈ Complex.slitPlane := by
      have h2 : (env "e" * t * (env "d")⁻¹ - env "c" * t) * (env "e" * t * (env "d")⁻¹ + env "c" * t) = 0 := by
        field_simp
        linear_combination -t ^ 2 * k
      rcases mul_eq_zero.1 h2 with h3 | h3
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 + env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem hT.1
      · have h4 : 1 + env "e" * t * (env "d")⁻¹ = 1 - env "c" * t := by linear_combination h3
        rw [h4]
        exact two_mul_inv_mem hT.2
    have dl := (LogOn.offCut E).slope (slope_two_over d0 u0) hs
    have hl := lnDefined_offCut E hs
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule2_listRule10Section7_3_1_v2fractional_complex : CRule.HoldsFX rule2_listRule10Section7_3_1.heads rule2_listRule10Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule2_listRule10Section7_3_1.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule2_listRule10Section7_3_1] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨k, e0⟩ := hc
      have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_two_over d0 u0).moves (neg_ne_zero.2 (mul_ne_zero e0 (inv_ne_zero u0)))
      have r0 := (slope_one_add_ratio d0 u0).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule2_listRule10Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule2_listRule10Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_over d0 u0
    have dl := (LogOn.offCut E).slope sl hcut
    have hl : (Interp.complex.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := lnDefined_offCut E hcut
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * env "p" * (env "e")⁻¹ else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rule2_listRule10Section7_3_1` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule2_listRule10Section7_3_1_real_form : CRule := {rule2_listRule10Section7_3_1 with
  id := rule2_listRule10Section7_3_1.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule2_listRule10Section7_3_1_real_form` uses. -/
def rule2_listRule10Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule2_listRule10Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule2_listRule10Section7_3_1_real_form.heads rule2_listRule10Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule2_listRule10Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule2_listRule10Section7_3_1_real_form, rule2_listRule10Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_over d0 u0
    have dl := (LogOn.abs E).slope sl sl.1
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (lnDefined_abs_real E _).2 sl.1
    have hla : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := absDefined_real E _
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule2_listRule2_v2fractional_complex : CRule.HoldsFX rule2_listRule2.heads rule2_listRule2 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule2_listRule2.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule2_listRule2] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨k, e0⟩ := hc
      have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_two_over d0 u0).moves (neg_ne_zero.2 (mul_ne_zero e0 (inv_ne_zero u0)))
      have r0 := (slope_one_add_ratio d0 u0).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule2_listRule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule2_listRule2, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_over d0 u0
    have dl := (LogOn.offCut E).slope sl hcut
    have hl : (Interp.complex.withExt E).lnDefined (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := lnDefined_offCut E hcut
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * env "p" * (env "e")⁻¹ else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rule2_listRule2` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule2_listRule2_real_form : CRule := {rule2_listRule2 with
  id := rule2_listRule2.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p"))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "p")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule2_listRule2_real_form` uses. -/
def rule2_listRule2_real_form.heads : List OSR.HeadSem := []

theorem rule2_listRule2_real_form_v2fractional_real : CRule.HoldsFX rule2_listRule2_real_form.heads rule2_listRule2_real_form .real :=
  ⟨by simp [Supported, rule2_listRule2_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule2_listRule2_real_form, rule2_listRule2] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨k, e0⟩ := hc
    have d0 : ¬env "d" = 0 := fun h => e0 (by simpa [h] using k)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_over d0 u0
    have dl := (LogOn.abs E).slope sl sl.1
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (lnDefined_abs_real E _).2 sl.1
    have hla : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := absDefined_real E _
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => env "b" * env "c" * env "p" * (env "e")⁻¹, _, fun v z => by ring,
      ((w4.const_mul (-1)).fun_mul dl).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

end OSR.Rubi.S7_3_3

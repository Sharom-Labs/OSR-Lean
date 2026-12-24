module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_4.Stated
public import OSR.Rubi.C7.S7_3_4.Stated4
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

/-! # Rubi section .3.4: integration by parts with a logarithm in the result, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_4

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule3_listRule23Section7_3_1_v2fractional_complex : CRule.HoldsFX rule3_listRule23Section7_3_1.heads rule3_listRule23Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule23Section7_3_1.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule23Section7_3_1] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_two_sub d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).moves (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (slope_one_add_ratio d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule23Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule23Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.offCut E).slope sl hcut
    have hl : (Interp.complex.withExt E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := lnDefined_offCut E hcut
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rule3_listRule23Section7_3_1` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule3_listRule23Section7_3_1_real_form : CRule := {rule3_listRule23Section7_3_1 with
  id := rule3_listRule23Section7_3_1.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule3_listRule23Section7_3_1_real_form` uses. -/
def rule3_listRule23Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule23Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule23Section7_3_1_real_form.heads rule3_listRule23Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule3_listRule23Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule23Section7_3_1_real_form, rule3_listRule23Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.abs E).slope sl sl.1
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (lnDefined_abs_real E _).2 sl.1
    have hla : (Interp.real.withExt E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := absDefined_real E _
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule3_listRule3_v2fractional_complex : CRule.HoldsFX rule3_listRule3.heads rule3_listRule3 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule3.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule3] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_two_sub d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).moves (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (slope_one_add_ratio d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.offCut E).slope sl hcut
    have hl : (Interp.complex.withExt E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := lnDefined_offCut E hcut
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rule3_listRule3` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule3_listRule3_real_form : CRule := {rule3_listRule3 with
  id := rule3_listRule3.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule3_listRule3_real_form` uses. -/
def rule3_listRule3_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule3_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule3_real_form.heads rule3_listRule3_real_form .real :=
  ⟨by simp [Supported, rule3_listRule3_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule3_real_form, rule3_listRule3] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.abs E).slope sl sl.1
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (lnDefined_abs_real E _).2 sl.1
    have hla : (Interp.real.withExt E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := absDefined_real E _
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule4_v2fractional_complex : CRule.HoldsFX rule4.heads rule4 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule4] at hc ht
      read_rule at hc ht ⊢
      obtain ⟨d0, e0⟩ := hc
      have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_two_sub d0 e0 (left_ne_zero_of_mul v0) (right_ne_zero_of_mul v0)).moves (mul_ne_zero d0 (inv_ne_zero v0))
      have r0 := (slope_one_add_ratio d0 (right_ne_zero_of_mul v0)).1
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.offCut E).slope sl hcut
    have hl : (Interp.complex.withExt E).lnDefined (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := lnDefined_offCut E hcut
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun s => if s = "I1" then -1 * env "b" * env "c" * env "p" * (env "d")⁻¹ else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
      generalize P.pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
      field_simp
      ring

/-- `rule4` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule4_real_form : CRule := {rule4 with
  id := rule4.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.var "d") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.pow (.var "d") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.int 2) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "e") (.var "x")) (.pow (.var "d") (.int (-1))))) (.int (-1)))))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule4_real_form` uses. -/
def rule4_real_form.heads : List OSR.HeadSem := []

theorem rule4_real_form_v2fractional_real : CRule.HoldsFX rule4_real_form.heads rule4_real_form .real :=
  ⟨by simp [Supported, rule4_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule4_real_form, rule4] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨d0, e0⟩ := hc
    have v0 : ¬t * (env "d" + env "e" * t) = 0 := by tauto
    have t0 := left_ne_zero_of_mul v0
    have u0 := right_ne_zero_of_mul v0
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul q0
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have hP : P.powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    obtain ⟨w1, w2, w3, w4⟩ := hasDerivAt_weight_powers L hθ (a := env "a") (b := env "b") hP
    have sl := slope_two_sub d0 e0 t0 u0
    have dl := (LogOn.abs E).slope sl sl.1
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹)) := (lnDefined_abs_real E _).2 sl.1
    have hla : (Interp.real.withExt E).fnDefined .abs (2 + -1 * 2 * (1 + env "e" * t * (env "d")⁻¹)⁻¹) := absDefined_real E _
    have r0 := (slope_one_add_ratio d0 u0).1
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p" * (env "d")⁻¹, _, fun v z => by ring,
      (w4.fun_mul dl).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N
    generalize P.pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p" + -1 * 1) = M
    field_simp
    ring⟩

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The derivative of `ln(k (a + b W))/(b c d)`, where `W' = c/(1 - c² x²)`. -/
theorem hasDerivAt_log_inverse {g : 𝕜 → 𝕜} {S : 𝕜 → Prop} (G : LogOn g S) {W : 𝕜 → 𝕜} {k a b c d e t : 𝕜}
    (he : e = -(c ^ 2 * d)) (b0 : ¬b = 0) (c0 : ¬c = 0) (u0 : ¬1 + -1 * c ^ 2 * t ^ 2 = 0) (d0 : ¬d = 0)
    (hW : HasDerivAt W (c * (1 + -1 * c ^ 2 * t ^ 2)⁻¹) t) (hS : S (k * (a + b * W t))) :
    HasDerivAt (fun v => g (k * (a + b * W v)) * (b * c * d)⁻¹) ((d + e * t ^ 2) * (a + b * W t))⁻¹ t := by
  have h0 := G.ne _ hS
  have k0 := left_ne_zero_of_mul h0
  have y0 := right_ne_zero_of_mul h0
  have h1 := G.comp (((hW.const_mul b).const_add a).const_mul k) hS
  refine (h1.mul_const _).congr_deriv ?_
  rw [he, show d + -(c ^ 2 * d) * t ^ 2 = d * (1 + -1 * c ^ 2 * t ^ 2) by ring]
  generalize a + b * W t = y at *
  generalize 1 + -1 * c ^ 2 * t ^ 2 = u at *
  field_simp

theorem quadratic_factors {c d e t y : 𝕜} (he : e = -(c ^ 2 * d)) (h : ¬(d + e * t ^ 2) * y = 0) : ¬d = 0 ∧ ¬y = 0 :=
  ⟨fun h0 => left_ne_zero_of_mul h (by rw [he, h0]; ring), right_ne_zero_of_mul h⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule19_v2fractional_complex : CRule.HoldsFX rule19.heads rule19 .complex :=
  holdsFX_offCut_near (by decide) (by simp [Supported, rule19.heads]) (fun E _ => cutThin_of_deriv fun env hc t ht => by
    have ic := InvCalc.complexWith E
    simp only [rule19] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    exact ⟨_, ⟨kd, h1⟩, ((hW.const_mul (env "b")).const_add (env "a")).const_mul _,
      mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero u0)))⟩) fun E _ env hc t hF => by
    have ic := invCalc_offLog E
    simp only [rule19, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1.1, quadratic_factors he hv.1.2, hv.2⟩ : _ ∧ _ ∧ _)
    obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    refine ⟨_, _, hasDerivAt_log_inverse (LogOn.offLog E) he b0 c0 u0 d0 hW hS, by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 : (offLog E).lnDefined _ := hv.2.2
    have h6 := hv.1
    tauto

/-- `rule19` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule19_real_form : CRule := {rule19 with
  id := rule19.id ++ "_real_form"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  offCutComplex := []}

/-- The heads `rule19_real_form` uses. -/
def rule19_real_form.heads : List OSR.HeadSem := []

theorem rule19_real_form_v2fractional_real : CRule.HoldsFX rule19_real_form.heads rule19_real_form .real :=
  ⟨by simp [Supported, rule19_real_form.heads], fun E _ => by
    have ic := InvCalc.realWith E
    refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
    simp only [rule19_real_form, rule19] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0, c0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1, quadratic_factors he hv.2⟩ : _ ∧ _)
    obtain ⟨h1, d0, y0⟩ := near.self_of_nhds
    obtain ⟨u0, hW⟩ := hasDerivAt_arctanh_scale ic h1
    refine ⟨_, _, hasDerivAt_log_inverse (LogOn.abs E) he b0 c0 u0 d0 hW (mul_ne_zero k0 y0), by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 := (lnDefined_abs_real E _).2 (mul_ne_zero k0 hv.2.2)
    have h6 := hv.1
    simp only [absDefined_real, and_true]
    tauto⟩

/-- Off the branch cut of the logarithm in the result. -/
theorem rule20_v2fractional_complex : CRule.HoldsFX rule20.heads rule20 .complex :=
  holdsFX_offCut_near (by decide) (by simp [Supported, rule20.heads]) (fun E _ => cutThin_of_deriv fun env hc t ht => by
    have ic := InvCalc.complexWith E
    simp only [rule20] at hc ht ⊢
    read_rule at hc ht ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    obtain ⟨h1, h2⟩ := ht
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    exact ⟨_, ⟨kd, h1⟩, ((hW.const_mul (env "b")).const_add (env "a")).const_mul _,
      mul_ne_zero k0 (mul_ne_zero b0 (mul_ne_zero c0 (inv_ne_zero u0)))⟩) fun E _ env hc t hF => by
    have ic := invCalc_offLog E
    simp only [rule20, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1.1, quadratic_factors he hv.1.2, hv.2⟩ : _ ∧ _ ∧ _)
    obtain ⟨h1, ⟨d0, y0⟩, hS⟩ := near.self_of_nhds
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    refine ⟨_, _, hasDerivAt_log_inverse (LogOn.offLog E) he b0 c0 u0 d0 hW hS, by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 : (offLog E).lnDefined _ := hv.2.2
    have h6 := hv.1
    tauto

/-- `rule20` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule20_real_form : CRule := {rule20 with
  id := rule20.id ++ "_real_form"
  result := (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.var "a"), (.var "b"), (.var "c")])) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.int (-1))))
  offCutComplex := []}

/-- The heads `rule20_real_form` uses. -/
def rule20_real_form.heads : List OSR.HeadSem := []

theorem rule20_real_form_v2fractional_real : CRule.HoldsFX rule20_real_form.heads rule20_real_form .real :=
  ⟨by simp [Supported, rule20_real_form.heads], fun E _ => by
    have ic := InvCalc.realWith E
    refine (Laws.realWith E).antideriv_near fun env hc t hF => ?_
    simp only [rule20_real_form, rule20] at hc hF ⊢
    read_rule at hc hF ⊢
    obtain ⟨⟨kd, k0⟩, he', b0⟩ := hc
    have he : env "e" = -(env "c" ^ 2 * env "d") := by linear_combination he'
    have near := hF.mono fun v hv => (⟨hv.1, quadratic_factors he hv.2⟩ : _ ∧ _)
    obtain ⟨h1, d0, y0⟩ := near.self_of_nhds
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul h1.1
    obtain ⟨u0, hW⟩ := hasDerivAt_arccoth_scale ic h1.1 h1.2
    refine ⟨_, _, hasDerivAt_log_inverse (LogOn.abs E) he b0 c0 u0 d0 hW (mul_ne_zero k0 y0), by ring, near.mono fun v hv => ?_⟩
    have h3 := mul_ne_zero (mul_ne_zero b0 c0) d0
    have h4 := (lnDefined_abs_real E _).2 (mul_ne_zero k0 hv.2.2)
    have h6 := hv.1
    simp only [absDefined_real, and_true]
    tauto⟩

end OSR.Rubi.S7_3_4

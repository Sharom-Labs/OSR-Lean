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

/-! # Rubi section .3.3: `arctanh(c xⁿ)` and `arccoth(c xⁿ)` over `d + e x`, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule13.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule13] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_affine u0).moves (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.complexWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * (PowerExt.complexWith E).pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.offCut E).slope (slope_affine u0) hcut
    have hl : (Interp.complex.withExt E).lnDefined (env "d" + env "e" * t) := lnDefined_offCut E hcut
    have y1 : (PowerExt.complexWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.complexWith E).pow t (env "n" + -1 * 1) = (PowerExt.complexWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 = Z at *
      generalize (PowerExt.complexWith E).pow t (env "n") = N at *
      field_simp
      ring

/-- `rule13` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule13_real_form : CRule := {rule13 with
  id := rule13.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule13_real_form` uses. -/
def rule13_real_form.heads : List OSR.HeadSem := []

theorem rule13_real_form_v2fractional_real : CRule.HoldsFX rule13_real_form.heads rule13_real_form .real :=
  ⟨by simp [Supported, rule13_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule13_real_form, rule13] at hc ht ⊢
    read_rule at hc ht ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.realWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * (PowerExt.realWith E).pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.abs E).slope (slope_affine u0) u0
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (env "d" + env "e" * t)) := (lnDefined_abs_real E _).2 u0
    have hla : (Interp.real.withExt E).fnDefined .abs (env "d" + env "e" * t) := absDefined_real E _
    have y1 : (PowerExt.realWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.realWith E).pow t (env "n" + -1 * 1) = (PowerExt.realWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 = Z at *
    generalize (PowerExt.realWith E).pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule13_listRule13_v2fractional_complex : CRule.HoldsFX rule13_listRule13.heads rule13_listRule13 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule13_listRule13.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule13_listRule13] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_affine u0).moves (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule13_listRule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule13_listRule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.complexWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * (PowerExt.complexWith E).pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.offCut E).slope (slope_affine u0) hcut
    have hl : (Interp.complex.withExt E).lnDefined (env "d" + env "e" * t) := lnDefined_offCut E hcut
    have y1 : (PowerExt.complexWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.complexWith E).pow t (env "n" + -1 * 1) = (PowerExt.complexWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 = Z at *
      generalize (PowerExt.complexWith E).pow t (env "n") = N at *
      field_simp
      ring

/-- `rule13_listRule13` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule13_listRule13_real_form : CRule := {rule13_listRule13 with
  id := rule13_listRule13.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule13_listRule13_real_form` uses. -/
def rule13_listRule13_real_form.heads : List OSR.HeadSem := []

theorem rule13_listRule13_real_form_v2fractional_real : CRule.HoldsFX rule13_listRule13_real_form.heads rule13_listRule13_real_form .real :=
  ⟨by simp [Supported, rule13_listRule13_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule13_listRule13_real_form, rule13_listRule13] at hc ht ⊢
    read_rule at hc ht ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.realWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * (PowerExt.realWith E).pow t (env "n")) := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne ic hT
    have t1 := ((hasDerivAt_arctanh_comp ic dx hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.abs E).slope (slope_affine u0) u0
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (env "d" + env "e" * t)) := (lnDefined_abs_real E _).2 u0
    have hla : (Interp.real.withExt E).fnDefined .abs (env "d" + env "e" * t) := absDefined_real E _
    have y1 : (PowerExt.realWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.realWith E).pow t (env "n" + -1 * 1) = (PowerExt.realWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 = Z at *
    generalize (PowerExt.realWith E).pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule14.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule14] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_affine u0).moves (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.complexWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * (PowerExt.complexWith E).pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * (PowerExt.complexWith E).pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_inv ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.offCut E).slope (slope_affine u0) hcut
    have hl : (Interp.complex.withExt E).lnDefined (env "d" + env "e" * t) := lnDefined_offCut E hcut
    have y1 : (PowerExt.complexWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.complexWith E).pow t (env "n" + -1 * 1) = (PowerExt.complexWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 = Z at *
      generalize (PowerExt.complexWith E).pow t (env "n") = N at *
      field_simp
      ring

/-- `rule14` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule14_real_form : CRule := {rule14 with
  id := rule14.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int (1))))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int (1)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (2)))) (.pow (.var "x") (.app2 .mul (.int (2)) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule14_real_form` uses. -/
def rule14_real_form.heads : List OSR.HeadSem := []

theorem rule14_real_form_v2fractional_real : CRule.HoldsFX rule14_real_form.heads rule14_real_form .real :=
  ⟨by simp [Supported, rule14_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule14_real_form, rule14] at hc ht ⊢
    read_rule at hc ht ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.realWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * (PowerExt.realWith E).pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * (PowerExt.realWith E).pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_inv ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.abs E).slope (slope_affine u0) u0
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (env "d" + env "e" * t)) := (lnDefined_abs_real E _).2 u0
    have hla : (Interp.real.withExt E).fnDefined .abs (env "d" + env "e" * t) := absDefined_real E _
    have y1 : (PowerExt.realWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.realWith E).pow t (env "n" + -1 * 1) = (PowerExt.realWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 = Z at *
    generalize (PowerExt.realWith E).pow t (env "n") = N at *
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule14_listRule14_v2fractional_complex : CRule.HoldsFX rule14_listRule14.heads rule14_listRule14 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule14_listRule14.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule14_listRule14] at hc ht
      read_rule at hc ht ⊢
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      obtain ⟨m1, m2⟩ := (slope_affine u0).moves (mul_ne_zero hc (inv_ne_zero u0))
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule14_listRule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule14_listRule14, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.complexWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * (PowerExt.complexWith E).pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * (PowerExt.complexWith E).pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_inv ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.offCut E).slope (slope_affine u0) hcut
    have hl : (Interp.complex.withExt E).lnDefined (env "d" + env "e" * t) := lnDefined_offCut E hcut
    have y1 : (PowerExt.complexWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.complexWith E).pow t (env "n" + -1 * 1) = (PowerExt.complexWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.complexWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun s => if s = "I1" then -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹) else 0, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      rw [x2, y2, g5]
      generalize 1 + -1 * (env "c" * (PowerExt.complexWith E).pow t (env "n")) ^ 2 = Z at *
      generalize (PowerExt.complexWith E).pow t (env "n") = N at *
      field_simp
      ring

/-- `rule14_listRule14` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule14_listRule14_real_form : CRule := {rule14_listRule14 with
  id := rule14_listRule14.id ++ "_real_form"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule14_listRule14_real_form` uses. -/
def rule14_listRule14_real_form.heads : List OSR.HeadSem := []

theorem rule14_listRule14_real_form_v2fractional_real : CRule.HoldsFX rule14_listRule14_real_form.heads rule14_listRule14_real_form .real :=
  ⟨by simp [Supported, rule14_listRule14_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule14_listRule14_real_form, rule14_listRule14] at hc ht ⊢
    read_rule at hc ht ⊢
    have e0 := hc
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hx : (PowerExt.realWith E).powDefined t (env "n") := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * (PowerExt.realWith E).pow t (env "n"))⁻¹ := by tauto
    have q0 : ¬(env "c" * (PowerExt.realWith E).pow t (env "n")) = 0 := by tauto
    obtain ⟨x1, x2, t0, dx⟩ := L.monomial (env "c") hx
    have g4 := one_sub_sq_ne_inv ic hT q0
    have t1 := ((hasDerivAt_arccoth_comp ic dx q0 hT).const_mul (env "b")).const_add (env "a")
    have dl := (LogOn.abs E).slope (slope_affine u0) u0
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (env "d" + env "e" * t)) := (lnDefined_abs_real E _).2 u0
    have hla : (Interp.real.withExt E).fnDefined .abs (env "d" + env "e" * t) := absDefined_real E _
    have y1 : (PowerExt.realWith E).powDefined t (env "n" + -1 * 1) := by
      have h := L.pow.shift_defined _ _ (-1) hx
      push_cast at h
      rwa [mul_one]
    have y2 : (PowerExt.realWith E).pow t (env "n" + -1 * 1) = (PowerExt.realWith E).pow t (env "n") * t⁻¹ := by
      rw [mul_one]
      simpa using L.pow.pow_add_int t (env "n") (-1) t0
    have g5 : 1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (env "n") ^ 2 = 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 := by ring
    have g6 : ¬1 + -1 * env "c" ^ 2 * (PowerExt.realWith E).pow t (2 * env "n") = 0 := by rwa [x2, g5]
    refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
      (dl.fun_mul t1).mul_const (env "e")⁻¹, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, ?_⟩
    beta_reduce
    rw [x2, y2, g5]
    generalize 1 + -1 * (env "c" * (PowerExt.realWith E).pow t (env "n")) ^ 2 = Z at *
    generalize (PowerExt.realWith E).pow t (env "n") = N at *
    field_simp
    ring⟩

end OSR.Rubi.S7_3_3

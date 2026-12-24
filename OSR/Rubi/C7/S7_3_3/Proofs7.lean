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

/-! # Rubi section .3.3: two logarithms in the result, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule3_listRule11Section7_3_1_v2fractional_complex : CRule.HoldsFX rule3_listRule11Section7_3_1.heads rule3_listRule11Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule11Section7_3_1.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule11Section7_3_1] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arctanh_scale (InvCalc.complexWith E) (c := env "c") (t := t) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := slope_moebius c0 k1 g1 u0
      have z := slope_moebius_ne (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination -(env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := (s2).moves z
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule11Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule11Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.offCut E).slope s1 (two_mul_inv_mem hT.1)
    have l2 := (LogOn.offCut E).slope s2 hcut
    have h1 : (Interp.complex.withExt E).lnDefined (2 * (1 + env "c" * t)⁻¹) := lnDefined_offCut E (two_mul_inv_mem hT.1)
    have h2 : (Interp.complex.withExt E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := lnDefined_offCut E hcut
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (Interp.complex.withExt E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (Interp.complex.withExt E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rule3_listRule11Section7_3_1` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule3_listRule11Section7_3_1_real_form : CRule := {rule3_listRule11Section7_3_1 with
  id := rule3_listRule11Section7_3_1.id ++ "_real_form"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule3_listRule11Section7_3_1_real_form` uses. -/
def rule3_listRule11Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule11Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule11Section7_3_1_real_form.heads rule3_listRule11Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule3_listRule11Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_two (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule11Section7_3_1_real_form, rule3_listRule11Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.abs E).slope s1 s1.1
    have l2 := (LogOn.abs E).slope s2 s2.1
    have h1 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (lnDefined_abs_real E _).2 s1.1
    have h1a : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := absDefined_real E _
    have h2 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (lnDefined_abs_real E _).2 s2.1
    have h2a : (Interp.real.withExt E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := absDefined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule3_listRule3_v2fractional_complex : CRule.HoldsFX rule3_listRule3.heads rule3_listRule3 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule3.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule3] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arctanh_scale (InvCalc.complexWith E) (c := env "c") (t := t) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := slope_moebius c0 k1 g1 u0
      have z := slope_moebius_ne (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination -(env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := (s2).moves z
      exact ⟨_, by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule3, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.offCut E).slope s1 (two_mul_inv_mem hT.1)
    have l2 := (LogOn.offCut E).slope s2 hcut
    have h1 : (Interp.complex.withExt E).lnDefined (2 * (1 + env "c" * t)⁻¹) := lnDefined_offCut E (two_mul_inv_mem hT.1)
    have h2 : (Interp.complex.withExt E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := lnDefined_offCut E hcut
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (Interp.complex.withExt E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (Interp.complex.withExt E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rule3_listRule3` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule3_listRule3_real_form : CRule := {rule3_listRule3 with
  id := rule3_listRule3.id ++ "_real_form"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x")))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule3_listRule3_real_form` uses. -/
def rule3_listRule3_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule3_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule3_real_form.heads rule3_listRule3_real_form .real :=
  ⟨by simp [Supported, rule3_listRule3_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_two (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule3_real_form, rule3_listRule3] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arctanh_scale ic hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.abs E).slope s1 s1.1
    have l2 := (LogOn.abs E).slope s2 s2.1
    have h1 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (lnDefined_abs_real E _).2 s1.1
    have h1a : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := absDefined_real E _
    have h2 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (lnDefined_abs_real E _).2 s2.1
    have h2a : (Interp.real.withExt E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := absDefined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule4_listRule12Section7_3_1_v2fractional_complex : CRule.HoldsFX rule4_listRule12Section7_3_1.heads rule4_listRule12Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4_listRule12Section7_3_1.heads])
    (fun E _ => cutThin_cons_of_deriv (cutThin_of_deriv fun env hc t ht => by
      simp only [rule4_listRule12Section7_3_1] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InvCalc.complexWith E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := slope_moebius c0 k1 g1 u0
      have z := slope_moebius_ne (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination -(env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := s2.moves z
      exact ⟨_, by tauto, m1, m2⟩) fun env hc t hF => by
      simp only [rule4_listRule12Section7_3_1, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF
      read_rule at hc hF ⊢
      refine ⟨fun v => 2 * (1 + env "c" * v)⁻¹ * -(env "c" * (1 + env "c" * v)⁻¹), hF.mono fun t ht => ?_⟩
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InvCalc.complexWith E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      obtain ⟨m1, m2⟩ := (slope_two_over_linear g1).moves (neg_ne_zero.2 (mul_ne_zero hc.2.1 (inv_ne_zero g1)))
      exact ⟨by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule4_listRule12Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4_listRule12Section7_3_1, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.offCut E).slope s1 hcut.1
    have l2 := (LogOn.offCut E).slope s2 hcut.2
    have h1 : (Interp.complex.withExt E).lnDefined (2 * (1 + env "c" * t)⁻¹) := lnDefined_offCut E hcut.1
    have h2 : (Interp.complex.withExt E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := lnDefined_offCut E hcut.2
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (Interp.complex.withExt E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (Interp.complex.withExt E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rule4_listRule12Section7_3_1` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule4_listRule12Section7_3_1_real_form : CRule := {rule4_listRule12Section7_3_1 with
  id := rule4_listRule12Section7_3_1.id ++ "_real_form"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule4_listRule12Section7_3_1_real_form` uses. -/
def rule4_listRule12Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule4_listRule12Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule4_listRule12Section7_3_1_real_form.heads rule4_listRule12Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule4_listRule12Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_two (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule4_listRule12Section7_3_1_real_form, rule4_listRule12Section7_3_1] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.abs E).slope s1 s1.1
    have l2 := (LogOn.abs E).slope s2 s2.1
    have h1 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (lnDefined_abs_real E _).2 s1.1
    have h1a : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := absDefined_real E _
    have h2 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (lnDefined_abs_real E _).2 s2.1
    have h2a : (Interp.real.withExt E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := absDefined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

/-- Off the branch cuts of the logarithms in the result. -/
theorem rule4_listRule4_v2fractional_complex : CRule.HoldsFX rule4_listRule4.heads rule4_listRule4 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4_listRule4.heads])
    (fun E _ => cutThin_cons_of_deriv (cutThin_of_deriv fun env hc t ht => by
      simp only [rule4_listRule4] at hc ht ⊢
      read_rule at hc ht ⊢
      obtain ⟨k0, c0, e0⟩ := hc
      have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
      have u0 : ¬env "d" + env "e" * t = 0 := by tauto
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InvCalc.complexWith E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      have s2 := slope_moebius c0 k1 g1 u0
      have z := slope_moebius_ne (c := env "c") (d := env "d") (e := env "e") (t := t) (fun h => k0 (by linear_combination -(env "c" * env "d" + env "e") * h)) g1 u0
      have m0 := mul_ne_zero k1 g1
      obtain ⟨m1, m2⟩ := s2.moves z
      exact ⟨_, by tauto, m1, m2⟩) fun env hc t hF => by
      simp only [rule4_listRule4, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF
      read_rule at hc hF ⊢
      refine ⟨fun v => 2 * (1 + env "c" * v)⁻¹ * -(env "c" * (1 + env "c" * v)⁻¹), hF.mono fun t ht => ?_⟩
      have g1 : ¬1 + env "c" * t = 0 := (fun h => (hasDerivAt_arccoth_scale (InvCalc.complexWith E) (by tauto : ¬env "c" * t = 0) (by tauto)).1 (by linear_combination (1 - env "c" * t) * h))
      obtain ⟨m1, m2⟩ := (slope_two_over_linear g1).moves (neg_ne_zero.2 (mul_ne_zero hc.2.1 (inv_ne_zero g1)))
      exact ⟨by tauto, m1, m2⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule4_listRule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4_listRule4, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    generalize PowerExt.complexWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.offCut E).slope s1 hcut.1
    have l2 := (LogOn.offCut E).slope s2 hcut.2
    have h1 : (Interp.complex.withExt E).lnDefined (2 * (1 + env "c" * t)⁻¹) := lnDefined_offCut E hcut.1
    have h2 : (Interp.complex.withExt E).lnDefined (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := lnDefined_offCut E hcut.2
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun s => if s = "I1" then env "b" * env "c" * (env "e")⁻¹ else -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z => by simp only [if_true, String.reduceEq, if_false]; ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), ?_, ?_, ?_⟩
    · repeat' first | assumption | apply And.intro | tauto
    · repeat' first | assumption | apply And.intro | tauto
    · beta_reduce
      simp only [if_true, String.reduceEq, if_false]
      generalize (Interp.complex.withExt E).ln (2 * (1 + env "c" * t)⁻¹) = A
      generalize (Interp.complex.withExt E).ln (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) = B
      have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
      rw [g5] at g4 ⊢
      have g6 := right_ne_zero_of_mul g4
      field_simp
      ring

/-- `rule4_listRule4` with `ln|u|` for `ln(u)`, for ℝ. -/
def rule4_listRule4_real_form : CRule := {rule4_listRule4 with
  id := rule4_listRule4.id ++ "_real_form"
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.pow (.var "e") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1)))))]
  offCutComplex := []}

/-- The heads `rule4_listRule4_real_form` uses. -/
def rule4_listRule4_real_form.heads : List OSR.HeadSem := []

theorem rule4_listRule4_real_form_v2fractional_real : CRule.HoldsFX rule4_listRule4_real_form.heads rule4_listRule4_real_form .real :=
  ⟨by simp [Supported, rule4_listRule4_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_two (by decide) fun env hc t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule4_listRule4_real_form, rule4_listRule4] at hc ht ⊢
    read_rule at hc ht ⊢
    clear hF
    generalize PowerExt.realWith E = P at *
    obtain ⟨k0, c0, e0⟩ := hc
    have k1 : ¬env "c" * env "d" + env "e" = 0 := fun h => k0 (by linear_combination (env "c" * env "d" - env "e") * h)
    have u0 : ¬env "d" + env "e" * t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have q0 : ¬env "c" * t = 0 := by tauto
    obtain ⟨g4, hθ⟩ := hasDerivAt_arccoth_scale ic q0 hT
    have g1 : ¬1 + env "c" * t = 0 := fun h => g4 (by linear_combination (1 - env "c" * t) * h)
    have m0 := mul_ne_zero k1 g1
    have s1 := slope_two_over_linear g1
    have s2 := slope_moebius c0 k1 g1 u0
    have l1 := (LogOn.abs E).slope s1 s1.1
    have l2 := (LogOn.abs E).slope s2 s2.1
    have h1 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) := (lnDefined_abs_real E _).2 s1.1
    have h1a : (Interp.real.withExt E).fnDefined .abs (2 * (1 + env "c" * t)⁻¹) := absDefined_real E _
    have h2 : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) := (lnDefined_abs_real E _).2 s2.1
    have h2a : (Interp.real.withExt E).fnDefined .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹) := absDefined_real E _
    have t1 := (hθ.const_mul (env "b")).const_add (env "a")
    refine ⟨_, fun _ => env "b" * env "c" * (env "e")⁻¹, fun _ => -1 * env "b" * env "c" * (env "e")⁻¹, _, fun v z₁ z₂ => by ring,
      (((t1.const_mul (-1)).fun_mul l1).mul_const (env "e")⁻¹).fun_add ((t1.fun_mul l2).mul_const (env "e")⁻¹), hasDerivAt_const _ _, hasDerivAt_const _ _, ?_⟩
    refine ⟨by tauto, by tauto, by tauto, ?_⟩
    beta_reduce
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * (1 + env "c" * t)⁻¹)) = A
    generalize (Interp.real.withExt E).ln ((Interp.real.withExt E).fn .abs (2 * env "c" * (env "d" + env "e" * t) * ((env "c" * env "d" + env "e") * (1 + env "c" * t))⁻¹)) = B
    have g5 : 1 + -1 * env "c" ^ 2 * t ^ 2 = (1 + env "c" * t) * (1 + -1 * env "c" * t) := by ring
    rw [g5] at g4 ⊢
    have g6 := right_ne_zero_of_mul g4
    field_simp
    ring⟩

end OSR.Rubi.S7_3_3

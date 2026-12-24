module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_2.Stated
public import OSR.Toolkit.ArctanPowers
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.CutResultSeveral
public import OSR.Toolkit.LogAbs
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: powers of `a + b arctanh(c x)` over `x`, by parts

The factor `2 arctanh(1 - 2/(1 - c x))` has the derivative `1/x`. Over ℝ it has a value on one side of 0 only, and the real
forms have `ln|x|` instead. -/

namespace OSR.Rubi.S7_3_2

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rule3_listRule3_v2fractional_complex : CRule.HoldsFX rule3_listRule3.heads rule3_listRule3 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule3.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule3] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := hc
      have h1 := (hasDerivAt_id' t).const_mul (-1 * env "c")
      exact ⟨_, by tauto, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule3, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    have hw : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t dl).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · tauto
    · tauto
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t) = W at *
      field_simp
      ring

/-- `rule3_listRule3` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rule3_listRule3_real_form : CRule := {rule3_listRule3 with
  id := rule3_listRule3.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rule3_listRule3_real_form` uses. -/
noncomputable def rule3_listRule3_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule3_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule3_real_form.heads rule3_listRule3_real_form .real :=
  ⟨by simp [Supported, rule3_listRule3_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule3_real_form, rule3_listRule3] at ht ⊢
    read_rule at ht ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    have hw : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs t) := lnDefined_abs_real.2 x0
    have ha : (Interp.real.withExt E).fnDefined .abs t := absDefined_real
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t dl).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((LogOn.abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t) = W at *
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro | tauto⟩

theorem rule3_listRule5Section7_3_1_v2fractional_complex : CRule.HoldsFX rule3_listRule5Section7_3_1.heads rule3_listRule5Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule3_listRule5Section7_3_1.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule3_listRule5Section7_3_1] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := hc
      have h1 := (hasDerivAt_id' t).const_mul (-1 * env "c")
      exact ⟨_, by tauto, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule3_listRule5Section7_3_1, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule3_listRule5Section7_3_1, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    have hw : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨k1, k2, k3⟩ := arctanh_moebius E hI hcut
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t dl).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · tauto
    · tauto
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t) = W at *
      field_simp
      ring

/-- `rule3_listRule5Section7_3_1` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rule3_listRule5Section7_3_1_real_form : CRule := {rule3_listRule5Section7_3_1 with
  id := rule3_listRule5Section7_3_1.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rule3_listRule5Section7_3_1_real_form` uses. -/
noncomputable def rule3_listRule5Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule3_listRule5Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule3_listRule5Section7_3_1_real_form.heads rule3_listRule5Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule3_listRule5Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule3_listRule5Section7_3_1_real_form, rule3_listRule5Section7_3_1] at ht ⊢
    read_rule at ht ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t) := by tauto
    have hw : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") := by tauto
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs t) := lnDefined_abs_real.2 x0
    have ha : (Interp.real.withExt E).fnDefined .abs t := absDefined_real
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by linear_combination h)
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t dl).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((LogOn.abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t) = W at *
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro | tauto⟩

theorem rule4_listRule4_v2fractional_complex : CRule.HoldsFX rule4_listRule4.heads rule4_listRule4 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4_listRule4.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule4_listRule4] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := left_ne_zero_of_mul (by tauto : ¬env "c" * t = 0)
      have h1 := (hasDerivAt_id' t).const_mul (env "c")
      exact ⟨_, by tauto, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule4_listRule4, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4_listRule4, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have hw : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have u0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have g5 : 1 + -1 * env "c" * t ≠ 0 := fun h => z0 (by field_simp; linear_combination (-1 - env "c" * t) * h)
    have g4 : -1 * env "c" * t ≠ 1 := fun h => z0 (by field_simp; linear_combination (-1 + env "c" * t) * h)
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut using 1; ring) g5 g4
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t (dl.fun_inv u0)).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · tauto
    · tauto
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹ = W at *
      field_simp
      ring

/-- `rule4_listRule4` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rule4_listRule4_real_form : CRule := {rule4_listRule4 with
  id := rule4_listRule4.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rule4_listRule4_real_form` uses. -/
noncomputable def rule4_listRule4_real_form.heads : List OSR.HeadSem := []

theorem rule4_listRule4_real_form_v2fractional_real : CRule.HoldsFX rule4_listRule4_real_form.heads rule4_listRule4_real_form .real :=
  ⟨by simp [Supported, rule4_listRule4_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule4_listRule4_real_form, rule4_listRule4] at ht ⊢
    read_rule at ht ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have hw : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs t) := lnDefined_abs_real.2 x0
    have ha : (Interp.real.withExt E).fnDefined .abs t := absDefined_real
    have u0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t (dl.fun_inv u0)).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((LogOn.abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹ = W at *
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro | tauto⟩

theorem rule4_listRule6Section7_3_1_v2fractional_complex : CRule.HoldsFX rule4_listRule6Section7_3_1.heads rule4_listRule6Section7_3_1 .complex :=
  holdsFX_offCut_values (by decide) (by simp [Supported, rule4_listRule6Section7_3_1.heads])
    (fun E _ => cutThin_of_deriv fun env hc t ht => by
      simp only [rule4_listRule6Section7_3_1] at hc ht
      read_rule at hc ht ⊢
      have c0 : ¬env "c" = 0 := left_ne_zero_of_mul (by tauto : ¬env "c" * t = 0)
      have h1 := (hasDerivAt_id' t).const_mul (env "c")
      exact ⟨_, by tauto, h1, by simpa using c0⟩) fun E _ env hc t ht hcut => by
    have L := Laws.complexWith E
    have ic := InvCalc.complexWith E
    simp only [rule4_listRule6Section7_3_1, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht hcut
    simp only [SeveralAt, rule4_listRule6Section7_3_1, forall_eq, List.mem_cons, List.not_mem_nil, or_false, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    read_rule at hc ht hcut ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.complex.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have hw : (PowerExt.complexWith E).powDefined (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    have hI : HasDerivAt (fun v => -1 * env "c" * v) (-1 * env "c") t := by simpa using (hasDerivAt_id' t).const_mul (-1 * env "c")
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have u0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have g5 : 1 + -1 * env "c" * t ≠ 0 := fun h => z0 (by field_simp; linear_combination (-1 - env "c" * t) * h)
    have g4 : -1 * env "c" * t ≠ 1 := fun h => z0 (by field_simp; linear_combination (-1 + env "c" * t) * h)
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨k1, k2, k3⟩ := arccoth_moebius E hI (by convert hcut using 1; ring) g5 g4
    have m2 : (-1 : ℂ) * 2 = -2 := by norm_num
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t (dl.fun_inv u0)).const_mul (env "b")).const_add (env "a")
    have hB := (((L.pow.deriv _ _ hw).comp t dA).const_mul 2).fun_mul k3
    simp only [m2]
    refine ⟨_, fun _ => -2 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
      ring
    · tauto
    · tauto
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.complexWith E).pow (env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.complex.withExt E).fn .arctanh (env "c" * t)⁻¹ = W at *
      field_simp
      ring

/-- `rule4_listRule6Section7_3_1` over ℝ, with `ln|x|` for the factor whose derivative is `1/x`. -/
def rule4_listRule6Section7_3_1_real_form : CRule := {rule4_listRule6Section7_3_1 with
  id := rule4_listRule6Section7_3_1.id ++ "_real_form"
  result := .app2 .add (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.app1 .ln (.app1 .abs (.var "x")))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "p")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.app2 .mul (.int (-1)) (.int 1)))) (.app1 .ln (.app1 .abs (.var "x")))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int (-1))))]
  conditions := []
  offCutComplex := []}

/-- The heads `rule4_listRule6Section7_3_1_real_form` uses. -/
noncomputable def rule4_listRule6Section7_3_1_real_form.heads : List OSR.HeadSem := []

theorem rule4_listRule6Section7_3_1_real_form_v2fractional_real : CRule.HoldsFX rule4_listRule6Section7_3_1_real_form.heads rule4_listRule6Section7_3_1_real_form .real :=
  ⟨by simp [Supported, rule4_listRule6Section7_3_1_real_form.heads], fun E _ => by
    have L := Laws.realWith E
    have ic := InvCalc.realWith E
    refine L.rec_one fun env _ t hF => ?_
    have ht := hF.self_of_nhds
    simp only [rule4_listRule6Section7_3_1_real_form, rule4_listRule6Section7_3_1] at ht ⊢
    read_rule at ht ⊢
    have x0 : ¬t = 0 := by tauto
    have hT : (Interp.real.withExt E).fnDefined .arctanh (env "c" * t)⁻¹ := by tauto
    have hw : (PowerExt.realWith E).powDefined (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") := by tauto
    have dl : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
    have z0 := ic.arctanh_ne _ hT
    have hl : (Interp.real.withExt E).lnDefined ((Interp.real.withExt E).fn .abs t) := lnDefined_abs_real.2 x0
    have ha : (Interp.real.withExt E).fnDefined .abs t := absDefined_real
    have u0 : ¬env "c" * t = 0 := by tauto
    have c0 : ¬env "c" = 0 := left_ne_zero_of_mul u0
    have z1 : ¬1 + -1 * env "c" ^ 2 * t ^ 2 = 0 := fun h => z0 (by field_simp; linear_combination -h)
    obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
    have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
    have dA := (((ic.arctanh_at _ hT).comp t (dl.fun_inv u0)).const_mul (env "b")).const_add (env "a")
    have hB := ((L.pow.deriv _ _ hw).comp t dA).fun_mul ((LogOn.abs E).deriv t x0)
    refine ⟨_, fun _ => -1 * env "b" * env "c" * env "p", _, fun v z => ?_, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply]
    rotate_right
    · simp only [Function.comp_apply, e1, e2]
      generalize (PowerExt.realWith E).pow (env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹) (env "p") = N at *
      generalize env "a" + env "b" * (Interp.real.withExt E).fn .arctanh (env "c" * t)⁻¹ = W at *
      field_simp
      ring
    all_goals
      repeat' first | assumption | apply And.intro | tauto⟩

end OSR.Rubi.S7_3_2

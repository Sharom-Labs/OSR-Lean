module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_3_5.Stated
public import OSR.Toolkit.ArctanhOfFunction
public import OSR.Toolkit.BranchCutConstants
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.RewrittenIntegrand
public import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: integration by parts, and `arctanh` as two logarithms, over ℝ and over ℂ -/

namespace OSR.Rubi.S7_3_5

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem rule7_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7.conditions rule7.body rule7.result rule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule7_v2fractional_real : CRule.HoldsFX rule7.heads rule7 .real :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads], fun E _ => rule7_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule7_listRule7_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7_listRule7.conditions rule7_listRule7.body rule7_listRule7.result rule7_listRule7.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7_listRule7] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule7_listRule7_v2fractional_real : CRule.HoldsFX rule7_listRule7.heads rule7_listRule7 .real :=
  ⟨by simp [Supported, rule7_listRule7.heads], fun E _ => rule7_listRule7_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_listRule7_v2fractional_complex : CRule.HoldsFX rule7_listRule7.heads rule7_listRule7 .complex :=
  ⟨by simp [Supported, rule7_listRule7.heads], fun E _ => rule7_listRule7_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule7_listRule7Section7_3_2_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule7_listRule7Section7_3_2.conditions rule7_listRule7Section7_3_2.body rule7_listRule7Section7_3_2.result rule7_listRule7Section7_3_2.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule7_listRule7Section7_3_2] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arctanh_comp ic (dl (env "c") (env "d")) hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne ic hT
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t) = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule7_listRule7Section7_3_2_v2fractional_real : CRule.HoldsFX rule7_listRule7Section7_3_2.heads rule7_listRule7Section7_3_2 .real :=
  ⟨by simp [Supported, rule7_listRule7Section7_3_2.heads], fun E _ => rule7_listRule7Section7_3_2_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule7_listRule7Section7_3_2_v2fractional_complex : CRule.HoldsFX rule7_listRule7Section7_3_2.heads rule7_listRule7Section7_3_2 .complex :=
  ⟨by simp [Supported, rule7_listRule7Section7_3_2.heads], fun E _ => rule7_listRule7Section7_3_2_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule8_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8.conditions rule8.body rule8.result rule8.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_inv ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule8_v2fractional_real : CRule.HoldsFX rule8.heads rule8 .real :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  ⟨by simp [Supported, rule8.heads], fun E _ => rule8_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule8_listRule8_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8_listRule8.conditions rule8_listRule8.body rule8_listRule8.result rule8_listRule8.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8_listRule8] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_inv ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule8_listRule8_v2fractional_real : CRule.HoldsFX rule8_listRule8.heads rule8_listRule8 .real :=
  ⟨by simp [Supported, rule8_listRule8.heads], fun E _ => rule8_listRule8_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_listRule8_v2fractional_complex : CRule.HoldsFX rule8_listRule8.heads rule8_listRule8 .complex :=
  ⟨by simp [Supported, rule8_listRule8.heads], fun E _ => rule8_listRule8_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule8_listRule8Section7_3_2_reduction [CharZero 𝕜] (L : Laws I P) (ic : InvCalc I) :
    AntiderivRecHoldsF I P "x" rule8_listRule8Section7_3_2.conditions rule8_listRule8Section7_3_2.body rule8_listRule8Section7_3_2.result rule8_listRule8Section7_3_2.integrals := by
  refine L.rec_one fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule8_listRule8Section7_3_2] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨m1, f0⟩ := hc
  have fm : ¬env "f" * (env "m" + 1) = 0 := mul_ne_zero f0 m1
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have hw : P.powDefined (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") := by tauto
  have hz : P.powDefined (env "e" + env "f" * t) (env "m") := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  have z0 := ic.arctanh_ne _ hT
  obtain ⟨w1, e1⟩ := InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" + -1 * 1 = _)
  have e2 := (InverseWeight.shift L hw (-1) (by push_cast; ring : env "p" - 1 = _)).2
  obtain ⟨w3, e3⟩ := InverseWeight.shift L hz 1 (by push_cast; ring : env "m" + 1 = _)
  have e4 := (InverseWeight.shift L hz 0 (by push_cast; ring : env "m" + 1 - 1 = _)).2
  have dl : ∀ a b : 𝕜, HasDerivAt (fun v => a + b * v) b t := fun a b => by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have dA := ((hasDerivAt_arccoth_comp ic (dl (env "c") (env "d")) u0 hT).const_mul (env "b")).const_add (env "a")
  have hB := (((L.pow.deriv _ _ w3).comp t (dl (env "e") (env "f"))).fun_mul ((L.pow.deriv _ _ hw).comp t dA)).mul_const
    (env "f" * (env "m" + 1))⁻¹
  have z1 : ¬1 + -1 * (env "c" + env "d" * t) ^ 2 = 0 := one_sub_sq_ne_inv ic hT u0
  refine ⟨fun v => P.pow (env "e" + env "f" * v) (env "m" + 1) * P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * v)⁻¹) (env "p") * (env "f" * (env "m" + 1))⁻¹,
    fun _ => -1 * env "b" * env "d" * env "p" * (env "f" * (env "m" + 1))⁻¹, _,
    fun v z => by ring, hB, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · clear hB dA dl
    simp only [Function.comp_apply, e1, e2, e3, e4]
    generalize P.pow (env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹) (env "p") = N at *
    generalize env "a" + env "b" * I.fn .arctanh (env "c" + env "d" * t)⁻¹ = W at *
    generalize P.pow (env "e" + env "f" * t) (env "m") = M at *
    generalize 1 + -1 * (env "c" + env "d" * t) ^ 2 = Z at *
    field_simp
    ring
  all_goals
    repeat' first | assumption | apply And.intro | tauto

theorem rule8_listRule8Section7_3_2_v2fractional_real : CRule.HoldsFX rule8_listRule8Section7_3_2.heads rule8_listRule8Section7_3_2 .real :=
  ⟨by simp [Supported, rule8_listRule8Section7_3_2.heads], fun E _ => rule8_listRule8Section7_3_2_reduction (.realWith E) (InvCalc.realWith E)⟩

theorem rule8_listRule8Section7_3_2_v2fractional_complex : CRule.HoldsFX rule8_listRule8Section7_3_2.heads rule8_listRule8Section7_3_2 .complex :=
  ⟨by simp [Supported, rule8_listRule8Section7_3_2.heads], fun E _ => rule8_listRule8Section7_3_2_reduction (.complexWith E) (InvCalc.complexWith E)⟩

theorem rule13_u_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule13_u.conditions rule13_u.body rule13_u.result rule13_u.integrals := by
  refine L.rec_two (by decide) fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule13_u] at ht ⊢
  read_rule at ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t) := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : 1 + env "c" + env "d" * t = 1 + (env "c" + env "d" * t) := by ring
  have s2 : 1 + -1 * env "c" + -1 * env "d" * t = 1 + -(env "c" + env "d" * t) := by ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · rw [s1, s2, e]
    ring
  all_goals
    try rw [s1]
    try rw [s2]
    tauto

theorem rule13_u_v2fractional_real : CRule.HoldsFX rule13_u.heads rule13_u .real :=
  ⟨by simp [Supported, rule13_u.heads], fun E _ => rule13_u_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule13_u_v2fractional_complex : CRule.HoldsFX rule13_u.heads rule13_u .complex :=
  ⟨by simp [Supported, rule13_u.heads], fun E _ => rule13_u_rewrite (.complexWith E) (InvValues.complexWith E)⟩

theorem rule14_rewrite [CharZero 𝕜] (L : Laws I P) (V : InvValues I) :
    AntiderivRecHoldsF I P "x" rule14.conditions rule14.body rule14.result rule14.integrals := by
  refine L.rec_two (by decide) fun env _ t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rule14] at ht ⊢
  read_rule at ht ⊢
  have two : ¬(2 : 𝕜) = 0 := two_ne_zero
  have hT : I.fnDefined .arctanh (env "c" + env "d" * t)⁻¹ := by tauto
  have u0 : ¬env "c" + env "d" * t = 0 := by tauto
  obtain ⟨l1, l2, e⟩ := V.arctanh_ln _ hT
  have s1 : (1 + env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 + (env "c" + env "d" * t)⁻¹ := by field_simp; ring
  have s2 : (-1 + env "c" + env "d" * t) * (env "c" + env "d" * t)⁻¹ = 1 + -(env "c" + env "d" * t)⁻¹ := by field_simp; ring
  refine ⟨fun _ => 0, fun _ => 1 * 2⁻¹, fun _ => -1 * 1 * 2⁻¹, 0, fun v z₁ z₂ => by ring, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · rw [s1, s2, e]
    ring
  all_goals
    try rw [s1]
    try rw [s2]
    tauto

theorem rule14_v2fractional_real : CRule.HoldsFX rule14.heads rule14 .real :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_rewrite (.realWith E) (InvValues.realWith E)⟩

theorem rule14_v2fractional_complex : CRule.HoldsFX rule14.heads rule14 .complex :=
  ⟨by simp [Supported, rule14.heads], fun E _ => rule14_rewrite (.complexWith E) (InvValues.complexWith E)⟩

end OSR.Rubi.S7_3_5

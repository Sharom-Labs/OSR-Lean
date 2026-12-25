module

public import OSR.Rubi.C7.S7_1_6.Stated5
public import OSR.Toolkit.HalfAngles
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.WithExt
import OSR.Rubi.C8.S8_5.Lemmas
import OSR.Rubi.Stated.Common
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.HalfAnglesImaginary
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.6: `1/(a + b θ)` and `1/(a + b θ)²` for `θ = arcsinh (c + d x²)` with `c² = -1`

The results contain `CoshIntegral ((a + b θ)/(2 b))`, so the statement leaves out the points where this argument is on the
branch cut. The integrals are those of `OSR.Toolkit.HalfAngles`. -/

namespace OSR.Rubi.S7_1_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I}
  {Chi Shi : 𝕜 → 𝕜} {DC DS : Set 𝕜}

/-- The argument of `CoshIntegral` in the results. -/
abbrev halfArgument : Expr :=
  (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))))) (.pow (.app2 .mul (.int 2) (.var "b")) (.int (-1))))

theorem arcsinh_unit_parameters (C : HalfCalc I P) {c d t : 𝕜} (hc : c ^ 2 = -1)
    (h : I.fnDefined .arcsinh (c + d * t ^ 2)) : t ≠ 0 ∧ d ≠ 0 := by
  have h1 := (C.inv.arcsinh_root _ h).2
  constructor
  · rintro rfl
    exact h1 (by linear_combination hc)
  · rintro rfl
    exact h1 (by linear_combination hc)

/-- The root in the result of rule 10. -/
theorem arcsinh_unit_root (C : HalfCalc I P) {c y r : 𝕜} (hc : c ^ 2 = -1) (h : I.fnDefined .arcsinh y) (h1 : r = 1 + y ^ 2) :
    I.rootDefined r 2 ∧ I.root r 2 = (I.fn .cosh (I.fn .arcsinh y * 2⁻¹) + c * I.fn .sinh (I.fn .arcsinh y * 2⁻¹)) *
      (I.fn .cosh (I.fn .arcsinh y * 2⁻¹) + -(c * I.fn .sinh (I.fn .arcsinh y * 2⁻¹))) := by
  subst h1
  refine ⟨(C.inv.arcsinh_root _ h).1, ?_⟩
  rw [← C.val.cosh_arcsinh _ h]
  linear_combination (C.double (I.fn .arcsinh y)).1.1 - C.fn.hsq (I.fn .arcsinh y * 2⁻¹) +
    I.fn .sinh (I.fn .arcsinh y * 2⁻¹) ^ 2 * hc

theorem unit_neg_inv {c d : 𝕜} (hc : c ^ 2 = -1) (hd : d ≠ 0) : (c * d)⁻¹ = -(c * d⁻¹) := by
  refine inv_eq_of_mul_eq_one_right ?_
  field_simp
  linear_combination -hc

/-- The cut of the argument is thin. -/
theorem halfArgument_thin {E : Ext ℂ} {F : Expr} {cs : List Cond}
    (hcs : ∀ env, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env cs → env "c" ^ 2 = -1 ∧ env "b" ≠ 0)
    (hF : ∀ env, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) env F →
      (Interp.complex.withExt E).fnDefined .arcsinh (env "c" + env "d" * env "x" ^ 2)) :
    CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" cs F [halfArgument] :=
  cutThin_cons_of_deriv cutThin_nil fun env hc t ht => by
    have C := HalfCalc.complex E
    obtain ⟨hc2, b0⟩ := hcs env hc
    refine ⟨fun v => env "b" * ((Interp.complex.withExt E).root (1 + (env "c" + env "d" * v ^ 2) ^ 2) 2)⁻¹ * (2 * env "d" * v) *
      (2 * env "b")⁻¹, ht.mono fun v hv => ?_⟩
    have h := hF _ hv.1
    simp only [Function.update_self, ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne] at h
    obtain ⟨v0, d0⟩ := arcsinh_unit_parameters C hc2 h
    have hr := C.inv.arcsinh_root _ h
    have r0 := C.inv.root_ne hr.1 hr.2
    have b2 : (2 : ℂ) * env "b" ≠ 0 := mul_ne_zero two_ne_zero b0
    have hd := ((((C.inv.arcsinh _ h).comp v (half_square_deriv (env "c") (env "d") v)).const_mul (env "b")).const_add
      (env "a")).mul_const (2 * env "b")⁻¹
    refine ⟨?_, ?_, ?_⟩
    · read_rule
      tauto
    · read_rule
      exact hd.congr_deriv (by ring)
    · exact mul_ne_zero (mul_ne_zero (mul_ne_zero b0 (inv_ne_zero r0)) (mul_ne_zero (mul_ne_zero two_ne_zero d0) v0))
        (inv_ne_zero b2)

theorem rule7_at (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule7.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule7.body)
    (hD : ∀ᶠ v in 𝓝 t, evalF I P (Function.update env "x" v) halfArgument ∈ DC) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule7.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule7.result)
        (evalF I P (Function.update env "x" t) rule7.body) t := by
  have h02 := HalfArc.two_ne C
  simp [rule7, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head,
    shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def, C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two] at hcs hF hD ⊢
  simp only [mul_comm (2⁻¹ : 𝕜) (I.fn .arcsinh _)]
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨hc, hb0⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  obtain ⟨ht, hd⟩ := arcsinh_unit_parameters C hc ha.self_of_nhds
  have H := C.arcsinh_unit ht hd hc ha
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsinh (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h => h.elim id (K.ne_zero _ _)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0]
      | (filter_upwards [H.v_ne, H.p_near, hu, hD] with v h1 h2 h3 h4
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds hD.self_of_nhds
  have h := H.int_inv (b := b) (g := d⁻¹ * (b⁻¹ * 2⁻¹)) hu.self_of_nhds
    ((((e1.const_mul c).fun_add e2).const_mul (-(c * d⁻¹ * (b⁻¹ * 2⁻¹)))).congr_deriv (by
      linear_combination (-(d⁻¹ * (b⁻¹ * 2⁻¹)) * (b * (2 * d * t * ((I.fn .cosh (θ t * 2⁻¹) + c * I.fn .sinh (θ t * 2⁻¹)) *
        (I.fn .cosh (θ t * 2⁻¹) + -(c * I.fn .sinh (θ t * 2⁻¹))))⁻¹)) * (a + b * θ t)⁻¹ * I.fn .cosh (θ t * 2⁻¹)) * hc))
    (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [H.flip] with v h6
  rw [unit_neg_inv hc hd] at h6
  linear_combination (b⁻¹ * 2⁻¹ * (c * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹))) +
    (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹))))) * h6

theorem rule10_at (K : PowerCalc I P) (C : HalfCalc I P)
    (shi : IntegralCalc I ⟨"rubi1", "SinhIntegral"⟩ Shi (I.fn .sinh) DS)
    (chi : IntegralCalc I ⟨"rubi1", "CoshIntegral"⟩ Chi (I.fn .cosh) DC) (hDS : ∀ z, z ∈ DS)
    (env : String → 𝕜) (hcs : ∀ c ∈ rule10.conditions, CondF I P env c) (t : 𝕜)
    (hF : ∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule10.body)
    (hD : ∀ᶠ v in 𝓝 t, evalF I P (Function.update env "x" v) halfArgument ∈ DC) :
    (∀ᶠ v in 𝓝 t, DefinedF I P (Function.update env "x" v) rule10.result) ∧
      HasDerivAt (fun v => evalF I P (Function.update env "x" v) rule10.result)
        (evalF I P (Function.update env "x" t) rule10.body) t := by
  have h02 := HalfArc.two_ne C
  simp [rule10, CondF, DefinedF, DefinedArgsF, evalF, evalArgsF, shi.head, shi.dom, chi.head, chi.dom, hDS, C.fn.sinh_def,
    C.fn.cosh_def, h02, K.pow_neg_one, K.pow_two, pow_four_eq K] at hcs hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  have h04 : (4 : 𝕜) ≠ 0 := by
    rw [show (4 : 𝕜) = 2 * 2 by norm_num]; exact mul_ne_zero h02 h02
  obtain ⟨hc, hb0⟩ := hcs
  obtain ⟨ha, hi⟩ := hF
  obtain ⟨ht, hd⟩ := arcsinh_unit_parameters C hc ha.self_of_nhds
  have H := C.arcsinh_unit ht hd hc ha
  have hq : ∀ᶠ v in 𝓝 t, _ := ha.mono fun v h =>
    arcsinh_unit_root (r := 2 * c * d * v ^ 2 + d ^ 2 * v ^ 4) C hc h (by linear_combination -hc)
  have hu : ∀ᶠ v in 𝓝 t, (a + b * I.fn .arcsinh (c + d * v ^ 2)) ≠ 0 := hi.mono fun _ h =>
    h.elim id fun h => (pow_ne_zero_iff two_ne_zero).1 (K.ne_zero _ _ h)
  obtain ⟨θ, hθ⟩ : ∃ θ : 𝕜 → 𝕜, ∀ v, θ v = I.fn .arcsinh (c + d * v ^ 2) := ⟨_, fun _ => rfl⟩
  simp only [← hθ] at *
  refine ⟨?_, ?_⟩
  · repeat' apply And.intro
    all_goals first
      | assumption
      | solve | simp [hb0, hd, h04]
      | (filter_upwards [H.v_ne, H.p_near, hu, hD, hq] with v h1 h2 h3 h4 h9
         solve | simp_all)
  obtain ⟨e1, e2⟩ := C.chi_pair shi chi hDS hb0 (H.du (a := a) (b := b)) rfl hu.self_of_nhds hD.self_of_nhds
  have h := H.int_inv_sq (g := -(c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹))) (h := -(d⁻¹ * (b⁻¹ * 2⁻¹))) hu.self_of_nhds
    (((e1.fun_add (e2.const_mul c)).const_mul (-(c * d⁻¹ * ((b ^ 2)⁻¹ * 4⁻¹)))).congr_deriv (by ring))
    (by rw [show (4 : 𝕜) = 2 * 2 by norm_num]; field_simp) (by field_simp)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hq, H.flip] with v h5 h6
  rw [unit_neg_inv hc hd] at h6
  linear_combination -((a + b * θ v)⁻¹ * (v⁻¹ * (d⁻¹ * (b⁻¹ * 2⁻¹)))) * h5.2 +
    ((b ^ 2)⁻¹ * 4⁻¹ * ((I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹))) +
    c * (I.fn .cosh (a * (b⁻¹ * 2⁻¹)) * Shi ((a + b * θ v) * (b⁻¹ * 2⁻¹)) -
      I.fn .sinh (a * (b⁻¹ * 2⁻¹)) * Chi ((a + b * θ v) * (b⁻¹ * 2⁻¹))))) * h6

theorem rule7_v2fractional_complex : CRule.HoldsFX rule7.heads rule7 .complex :=
  ⟨by simp [Supported, rule7.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => by
    refine ⟨(halfArgument_thin (F := rule7.body) (cs := rule7.conditions) (fun env hc => ?_) fun env h => ?_), fun env hc t hF => ?_⟩
    · simp only [rule7] at hc
      read_rule at hc
      exact hc
    · simp only [rule7] at h
      read_rule at h
      exact h.1
    · have hF' := hF.mono fun v hv => (definedF_cutAway_complex rule7.body [halfArgument]).1 hv
      have h := rule7_at (PowerCalc.complexWith E) (HalfCalc.complex E)
        (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule7.heads])))
        (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule7.heads])))
        (fun _ => trivial) env hc t (hF'.mono fun v hv => hv.1) (hF'.mono fun v hv => (hv.2 _ List.mem_cons_self).2)
      exact ⟨h.1, h.2.congr_deriv (evalF_cutAway rule7.body [halfArgument]).symm⟩⟩

theorem rule10_v2fractional_complex : CRule.HoldsFX rule10.heads rule10 .complex :=
  ⟨by simp [Supported, rule10.heads, Heads.sinhIntegral, Heads.coshIntegral], fun E hE => by
    refine ⟨(halfArgument_thin (F := rule10.body) (cs := rule10.conditions) (fun env hc => ?_) fun env h => ?_), fun env hc t hF => ?_⟩
    · simp only [rule10] at hc
      read_rule at hc
      exact hc
    · simp only [rule10] at h
      read_rule at h
      exact h.1
    · have hF' := hF.mono fun v hv => (definedF_cutAway_complex rule10.body [halfArgument]).1 hv
      have h := rule10_at (PowerCalc.complexWith E) (HalfCalc.complex E)
        (S8_5.sinhIntegralCalc_complex (hE.single (by simp [rule10.heads])))
        (S8_5.coshIntegralCalc_complex (hE.single (by simp [rule10.heads])))
        (fun _ => trivial) env hc t (hF'.mono fun v hv => hv.1) (hF'.mono fun v hv => (hv.2 _ List.mem_cons_self).2)
      exact ⟨h.1, h.2.congr_deriv (evalF_cutAway rule10.body [halfArgument]).symm⟩⟩

end OSR.Rubi.S7_1_6

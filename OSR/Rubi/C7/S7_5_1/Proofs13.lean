module

public import OSR.Rubi.C7.S7_5_1.Stated
public import OSR.Toolkit.CutResultLaws
public import OSR.Toolkit.CutResultSeveral
public import OSR.Toolkit.ExponentialInverseHyperbolic
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.LogarithmSlopes
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ThreeLogarithms

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.1: `(a + b arcsech(c x))/(d + e x)` and `(a + b arccsch(c x))/(d + e x)` -/

namespace OSR.Rubi.S7_5_1

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

theorem pow_two_eq (L : Laws I P) (z : 𝕜) : P.pow z 2 = z ^ 2 := by simpa using L.pow.pow_int z 2

omit [CharZero 𝕜] in
theorem pow_two_ok (_ : Laws I P) (z : 𝕜) : ((∃ n, I.toInt? 2 = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z 2) ↔ True :=
  iff_true_intro (.inl ⟨2, by simp, by omega⟩)

/-- The arguments of the three logarithms are not 0, and they vary. -/
theorem rule11_arguments (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) (R : ReciprocalRoots I) (C : RootConjugate I) (X : ExpInverse I) {env : String → 𝕜} {t : 𝕜}
    (hc0 : env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2)
    (hF : ∀ᶠ v in 𝓝 t, (env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹) ∧ env "d" + env "e" * v ≠ 0) :
    (1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0 ∧
      1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0 ∧ 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * t)⁻¹))⁻¹ ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0) ∧
      ∃ f', HasDerivAt (fun v => 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * v)⁻¹))⁻¹) f' t ∧ f' ≠ 0 := by
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨sw, w1, -⟩ := hc.exp_neg_arcsech ic R C X L.fn hN
  obtain ⟨h, -, -, -⟩ := hc.arcsech_mul ic R C hN
  have l0 : (t * (I.root (1 + -(env "c" * t)) 2 * I.root (1 + env "c" * t) 2))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero t0 h.prod_ne)
  have k0 := mul_ne_zero c0 d0
  have m1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hR2 := L.root_sq _ hR
  obtain ⟨q1, q2⟩ := root_shift_ne (s := (-1)) (e := env "e") (R := I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) k0 m1 (by rw [L.root_sq _ hR]; ring)
  have z1 : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ ≠ 0 := by
    rw [show env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ by field_simp; ring]
    exact mul_ne_zero hy (inv_ne_zero t0)
  have f1 : ∀ v, 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + (env "e" + -1 * I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ := fun v => by rw [mul_inv (env "c" * env "d")]; ring
  have f2 : ∀ v, 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + (env "e" + I.root (-1 * env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ := fun v => by rw [mul_inv (env "c" * env "d")]; ring
  have f3 : ∀ v, 1 + 1 * (I.exp (2 * I.fn .arccosh (env "c" * v)⁻¹))⁻¹ = 1 + 1 * (I.exp (I.fn .arccosh (env "c" * v)⁻¹))⁻¹ ^ 2 := fun v => by rw [X.two, inv_pow]
  obtain ⟨p1, p2, p3⟩ := three_logs_ne sw.1 (one_pow 2) w1 (by rw [L.root_sq _ hR]; ring) k0 (inv_ne_zero u0) z1
  simp only [f1, f2, f3]
  refine ⟨⟨?_, ?_, p3⟩, sw.varies_affine l0 (mul_ne_zero q1 (inv_ne_zero k0)), sw.varies_affine l0 (mul_ne_zero q2 (inv_ne_zero k0)), sw.varies_square l0 one_ne_zero⟩
  · convert p1 using 1
    ring
  · convert p2 using 1
    ring

/-- At a point where the arguments of the three logarithms are off the branch cut. -/
theorem rule11_several (L : Laws I P) (ic : InvCalc I) (hc : CoshCalc I) (R : ReciprocalRoots I) (C : RootConjugate I) (X : ExpInverse I) {S : 𝕜 → Prop} (G : LogOn I.ln S)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc0 : Conds I P env rule11.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule11.body)
    (hcut : ∀ e ∈ rule11.offCutComplex, S (val I P (Function.update env "x" t) e)) :
    SeveralAt I P "x" rule11.integrals rule11.body rule11.result env t := by
  simp only [rule11, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc0 hF hcut
  read_rule at hc0 hF hcut
  simp only [pow_two_ok L, pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨c1, c2, c3⟩ := hcut
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, r3, H⟩ := G.arcsech_logs hc ic R C X L.fn (a := env "a") (b := env "b") hN hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have g1 := hS _ c1
  have g2 := hS _ c2
  have g3 := hS _ c3
  have E0 := X.ne (I.fn .arccosh (env "c" * t)⁻¹)
  have E2 := X.ne (2 * I.fn .arccosh (env "c" * t)⁻¹)
  have k0 : ¬env "c" * env "d" * I.exp (I.fn .arccosh (env "c" * t)⁻¹) = 0 := mul_ne_zero (mul_ne_zero c0 d0) E0
  have r5 := inv_ne_zero r3
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "e")⁻¹ else env "b" * (env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rule11, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    tauto
  · simp only [rule11, List.map_cons, List.map_nil]
    read_rule
    tauto
  · simp only [rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

theorem rule11_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule11.conditions rule11.body
    rule11.offCutComplex := by
  have key : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env rule11.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) rule11.body) →
      ∀ e ∈ rule11.offCutComplex, ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e)
          (f' v) v ∧ f' v ≠ 0 := fun env hc t hF e he => by
    classical
    have h : ∀ᶠ s in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" s) e ∧
        ∃ f', HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e) f' s ∧ f' ≠ 0 := by
      refine hF.eventually_nhds.mono fun s hs => ?_
      simp only [rule11, List.mem_cons, List.not_mem_nil, or_false] at hc hs he
      read_rule at hc hs
      simp only [pow_two_ok (Laws.complexWith E), pow_two_eq (Laws.complexWith E), and_self, true_and] at hc
      obtain ⟨-, h1, h2, h3⟩ := rule11_arguments (Laws.complexWith E) (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E) hc hs
      have h0 := hs.self_of_nhds
      have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero (left_ne_zero_of_mul h0.1.1) hc.1
      have E0 := (ExpInverse.complexWith E).ne ((Interp.complex.withExt E).fn .arccosh (env "c" * s)⁻¹)
      have E2 := (ExpInverse.complexWith E).ne (2 * (Interp.complex.withExt E).fn .arccosh (env "c" * s)⁻¹)
      have k1 := mul_ne_zero k0 E0
      rcases he with rfl | rfl | rfl
      · refine ⟨?_, by read_rule; exact h1⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h2⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h3⟩
        read_rule
        tauto
    exact ⟨fun v => if hv : ∃ f', HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e) f' v ∧
      f' ≠ 0 then hv.choose else 0, h.mono fun v hv => ⟨hv.1, by beta_reduce; rw [dite_eq_left hv.2]; exact hv.2.choose_spec⟩⟩
  exact cutThin_cons_of_deriv (cutThin_cons_of_deriv (cutThin_cons_of_deriv cutThin_nil
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule11]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule11]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule11])

/-- Off the branch cuts of the three logarithms. -/
theorem rule11_v2fractional_complex : CRule.HoldsFX rule11.heads rule11 .complex :=
  holdsFX_offCut_rec (by simp [rule11]) (by simp [Supported, rule11.heads]) (fun E _ => rule11_thin E) fun E _ env hc t hF => by
    have L := Laws.complexWith E
    refine L.rec_several_at (hF.eventually_nhds.mono fun s hs => ?_)
    exact rule11_several L (InvCalc.complexWith E) (CoshCalc.complexWith E) (.complex E) (.complex E) (ExpInverse.complexWith E) (.offCut E) (fun _ hz => lnDefined_offCut E hz) (L.conds hc)
      (hs.mono fun v hv => (L.read _ _).2.1 hv.1) fun e he => (L.read _ _).1 ▸ (hs.self_of_nhds.2 e he).2

/-- `rule11` over ℝ with `ln|u|` for the three logarithms. -/
def rule11_real_form : CRule := {rule11 with
  id := rule11.id ++ "_real_form"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "e") (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "e") (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))) (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "d")) (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1))))),
    ("I3", (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app1 .exp (.app2 .mul (.int 2) (.app1 .arccosh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int (-1)))))))) (.pow (.app2 .mul (.var "x") (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "x")))) (.int (-1)))))]}

noncomputable def rule11_real_form.heads : List OSR.HeadSem := []

theorem rule11_real_form_v2fractional_real : CRule.HoldsFX rule11_real_form.heads rule11_real_form .real := by
  refine ⟨by simp [Supported, rule11_real_form.heads], fun E _ => ?_⟩
  change AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule11_real_form.conditions rule11_real_form.body
    rule11_real_form.result rule11_real_form.integrals
  intro env hc0 t0 hF
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  have hc := CoshCalc.realWith E
  have R : ReciprocalRoots (Interp.real.withExt E) := .real E
  have C : RootConjugate (Interp.real.withExt E) := .real E
  have X := ExpInverse.realWith E
  replace hc0 := L.conds hc0
  refine L.rec_several_at (hF.eventually_nhds.mono fun t hF => ?_)
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule11_real_form, rule11] at hc0 hF
  read_rule at hc0 hF
  simp only [pow_two_ok L, pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := rule11_arguments L ic hc R C X hc0 hF
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (Interp.real.withExt E).fnDefined .arccosh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, r3, H⟩ := (LogOn.abs E).arcsech_logs hc ic R C X L.fn (a := env "a") (b := env "b") hN hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have E0 := X.ne ((Interp.real.withExt E).fn .arccosh (env "c" * t)⁻¹)
  have E2 := X.ne (2 * (Interp.real.withExt E).fn .arccosh (env "c" * t)⁻¹)
  have k0 : ¬env "c" * env "d" * (Interp.real.withExt E).exp ((Interp.real.withExt E).fn .arccosh (env "c" * t)⁻¹) = 0 := mul_ne_zero (mul_ne_zero c0 d0) E0
  have r5 := inv_ne_zero r3
  have aD : ∀ v : ℝ, (Interp.real.withExt E).fnDefined .abs v := absDefined_real E
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "e")⁻¹ else env "b" * (env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rule11_real_form, rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rule11_real_form, rule11, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [lnDefined_abs_real]
    tauto
  · simp only [rule11_real_form, rule11, List.map_cons, List.map_nil]
    read_rule
    simp only [lnDefined_abs_real]
    tauto
  · simp only [rule11_real_form, rule11, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

/-- The arguments of the three logarithms are not 0, and they vary. -/
theorem rule13_arguments (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) {env : String → 𝕜} {t : 𝕜}
    (hc0 : env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2)
    (hF : ∀ᶠ v in 𝓝 t, (env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹) ∧ env "d" + env "e" * v ≠ 0) :
    (1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * t)⁻¹) * (env "c" * env "d")⁻¹ ≠ 0 ∧
      1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * t)⁻¹) * (env "c" * env "d")⁻¹ ≠ 0 ∧ 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * t)⁻¹) ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹) f' t ∧ f' ≠ 0) ∧
      (∃ f', HasDerivAt (fun v => 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹) f' t ∧ f' ≠ 0) ∧
      ∃ f', HasDerivAt (fun v => 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * v)⁻¹)) f' t ∧ f' ≠ 0 := by
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨hk, -, sw, w1, -⟩ := ic.exp_arccsch X L.fn u0 hf
  have l0 : -(env "c" * (t ^ 2 * I.root (1 + (env "c" * t)⁻¹ ^ 2) 2))⁻¹ ≠ 0 :=
    neg_ne_zero.2 (inv_ne_zero (mul_ne_zero c0 (mul_ne_zero (pow_ne_zero 2 t0) (L.root_ne hk.1 hk.2))))
  have k0 := mul_ne_zero c0 d0
  have m1 : (-1 : 𝕜) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have hR2 := L.root_sq _ hR
  obtain ⟨q1, q2⟩ := root_shift_ne (s := 1) (e := env "e") (R := I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) k0 one_ne_zero (by rw [L.root_sq _ hR]; ring)
  have z1 : env "e" + env "c" * env "d" * (env "c" * t)⁻¹ ≠ 0 := by
    rw [show env "e" + env "c" * env "d" * (env "c" * t)⁻¹ = (env "d" + env "e" * t) * t⁻¹ by field_simp; ring]
    exact mul_ne_zero hy (inv_ne_zero t0)
  have f1 : ∀ v, 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹ = 1 + -1 * (env "e" + -1 * I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) := fun v => by ring
  have f2 : ∀ v, 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) * (env "c" * env "d")⁻¹ = 1 + -1 * (env "e" + I.root (env "c" ^ 2 * env "d" ^ 2 + env "e" ^ 2) 2) * (env "c" * env "d")⁻¹ * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) := fun v => by ring
  have f3 : ∀ v, 1 + -1 * I.exp (2 * I.fn .arcsinh (env "c" * v)⁻¹) = 1 + -1 * I.exp (I.fn .arcsinh (env "c" * v)⁻¹) ^ 2 := fun v => by rw [X.two]
  obtain ⟨p1, p2, p3⟩ := three_logs_ne sw.1 (by ring) w1 (by rw [L.root_sq _ hR]; ring) k0 (inv_ne_zero u0) z1
  simp only [f1, f2, f3]
  refine ⟨⟨?_, ?_, p3⟩, sw.varies_affine l0 (mul_ne_zero (mul_ne_zero m1 q1) (inv_ne_zero k0)), sw.varies_affine l0 (mul_ne_zero (mul_ne_zero m1 q2) (inv_ne_zero k0)), sw.varies_square l0 m1⟩
  · convert p1 using 1
    ring
  · convert p2 using 1
    ring

/-- At a point where the arguments of the three logarithms are off the branch cut. -/
theorem rule13_several (L : Laws I P) (ic : InvCalc I) (X : ExpInverse I) {S : 𝕜 → Prop} (G : LogOn I.ln S)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc0 : Conds I P env rule13.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule13.body)
    (hcut : ∀ e ∈ rule13.offCutComplex, S (val I P (Function.update env "x" t) e)) :
    SeveralAt I P "x" rule13.integrals rule13.body rule13.result env t := by
  simp only [rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc0 hF hcut
  read_rule at hc0 hF hcut
  simp only [pow_two_ok L, pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨c1, c2, c3⟩ := hcut
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ I.fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, H⟩ := G.arccsch_logs ic X L.fn (a := env "a") (b := env "b") u0 hf hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have g1 := hS _ c1
  have g2 := hS _ c2
  have g3 := hS _ c3
  have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  have k1 : ¬env "c" * env "e" = 0 := mul_ne_zero c0 e0
  have k2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "c" * env "e")⁻¹ else env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rule13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    tauto
  · simp only [rule13, List.map_cons, List.map_nil]
    read_rule
    tauto
  · simp only [rule13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

theorem rule13_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule13.conditions rule13.body
    rule13.offCutComplex := by
  have key : ∀ env : String → ℂ, Conds (Interp.complex.withExt E) (PowerExt.complexWith E) env rule13.conditions → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) rule13.body) →
      ∀ e ∈ rule13.offCutComplex, ∃ f' : ℂ → ℂ, ∀ᶠ v in 𝓝 t,
        Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e ∧
        HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e)
          (f' v) v ∧ f' v ≠ 0 := fun env hc t hF e he => by
    classical
    have h : ∀ᶠ s in 𝓝 t, Dom (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" s) e ∧
        ∃ f', HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e) f' s ∧ f' ≠ 0 := by
      refine hF.eventually_nhds.mono fun s hs => ?_
      simp only [rule13, List.mem_cons, List.not_mem_nil, or_false] at hc hs he
      read_rule at hc hs
      simp only [pow_two_ok (Laws.complexWith E), pow_two_eq (Laws.complexWith E), and_self, true_and] at hc
      obtain ⟨-, h1, h2, h3⟩ := rule13_arguments (Laws.complexWith E) (InvCalc.complexWith E) (ExpInverse.complexWith E) hc hs
      have h0 := hs.self_of_nhds
      have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero (left_ne_zero_of_mul h0.1.1) hc.1
      have E0 := (ExpInverse.complexWith E).ne ((Interp.complex.withExt E).fn .arcsinh (env "c" * s)⁻¹)
      have E2 := (ExpInverse.complexWith E).ne (2 * (Interp.complex.withExt E).fn .arcsinh (env "c" * s)⁻¹)
      have k1 := mul_ne_zero k0 E0
      rcases he with rfl | rfl | rfl
      · refine ⟨?_, by read_rule; exact h1⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h2⟩
        read_rule
        tauto
      · refine ⟨?_, by read_rule; exact h3⟩
        read_rule
        tauto
    exact ⟨fun v => if hv : ∃ f', HasDerivAt (fun v => val (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) e) f' v ∧
      f' ≠ 0 then hv.choose else 0, h.mono fun v hv => ⟨hv.1, by beta_reduce; rw [dite_eq_left hv.2]; exact hv.2.choose_spec⟩⟩
  exact cutThin_cons_of_deriv (cutThin_cons_of_deriv (cutThin_cons_of_deriv cutThin_nil
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule13]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule13]))
    fun env hc t hF => key env hc t (hF.mono fun v hv => hv.1) _ (by simp [rule13])

/-- Off the branch cuts of the three logarithms. -/
theorem rule13_v2fractional_complex : CRule.HoldsFX rule13.heads rule13 .complex :=
  holdsFX_offCut_rec (by simp [rule13]) (by simp [Supported, rule13.heads]) (fun E _ => rule13_thin E) fun E _ env hc t hF => by
    have L := Laws.complexWith E
    refine L.rec_several_at (hF.eventually_nhds.mono fun s hs => ?_)
    exact rule13_several L (InvCalc.complexWith E) (ExpInverse.complexWith E) (.offCut E) (fun _ hz => lnDefined_offCut E hz) (L.conds hc)
      (hs.mono fun v hv => (L.read _ _).2.1 hv.1) fun e he => (L.read _ _).1 ▸ (hs.self_of_nhds.2 e he).2

/-- `rule13` over ℝ with `ln|u|` for the three logarithms. -/
def rule13_real_form : CRule := {rule13 with
  id := rule13.id ++ "_real_form"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1)))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I1"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I2"))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.app2 .mul (.var "c") (.var "e")) (.int (-1)))) (.var "I3")))
  integrals := [("I1", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2))))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I2", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.var "e") (.app2 .root (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "d") (.int 2))) (.pow (.var "e") (.int 2))) (.int 2)))) (.app1 .exp (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.pow (.app2 .mul (.var "c") (.var "d")) (.int (-1))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1))))),
    ("I3", (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.app1 .exp (.app2 .mul (.int 2) (.app1 .arcsinh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))))))) (.pow (.app2 .mul (.pow (.var "x") (.int 2)) (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1))))) (.int 2))) (.int (-1)))))]}

noncomputable def rule13_real_form.heads : List OSR.HeadSem := []

theorem rule13_real_form_v2fractional_real : CRule.HoldsFX rule13_real_form.heads rule13_real_form .real := by
  refine ⟨by simp [Supported, rule13_real_form.heads], fun E _ => ?_⟩
  change AntiderivRecHoldsF (Interp.real.withExt E) (PowerExt.realWith E) "x" rule13_real_form.conditions rule13_real_form.body
    rule13_real_form.result rule13_real_form.integrals
  intro env hc0 t0 hF
  have L := Laws.realWith E
  have ic := InvCalc.realWith E
  have X := ExpInverse.realWith E
  replace hc0 := L.conds hc0
  refine L.rec_several_at (hF.eventually_nhds.mono fun t hF => ?_)
  replace hF := hF.mono fun v hv => (L.read _ _).2.1 hv
  simp only [rule13_real_form, rule13] at hc0 hF
  read_rule at hc0 hF
  simp only [pow_two_ok L, pow_two_eq L, and_self, true_and] at hc0
  obtain ⟨⟨c1, c2, c3⟩, -⟩ := rule13_arguments L ic X hc0 hF
  obtain ⟨d0, e0, hR⟩ := hc0
  have hN : ∀ᶠ v in 𝓝 t, env "c" * v ≠ 0 ∧ (Interp.real.withExt E).fnDefined .arcsinh (env "c" * v)⁻¹ := hF.mono fun v hv => by tauto
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have hy : env "d" + env "e" * t ≠ 0 := by
    have := hF.self_of_nhds
    tauto
  have c0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  obtain ⟨r1, r2, H⟩ := (LogOn.abs E).arccsch_logs ic X L.fn (a := env "a") (b := env "b") u0 hf hy d0 e0 (L.root_sq _ hR) c1 c2 c3
  have r4 := r1.1
  have k0 : ¬env "c" * env "d" = 0 := mul_ne_zero c0 d0
  have k1 : ¬env "c" * env "e" = 0 := mul_ne_zero c0 e0
  have k2 : ¬env "c" ^ 2 * t ^ 2 = 0 := mul_ne_zero (pow_ne_zero 2 c0) (pow_ne_zero 2 t0)
  have aD : ∀ v : ℝ, (Interp.real.withExt E).fnDefined .abs v := absDefined_real E
  refine ⟨_, fun n => if n = "I3" then -1 * env "b" * (env "c" * env "e")⁻¹ else env "b" * (env "c" * env "e")⁻¹, _, fun v z => ?_, H, ?_, fun z => ?_, ?_⟩
  · simp only [rule13_real_form, rule13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    ring
  · simp only [rule13_real_form, rule13, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false]
    read_rule
    simp only [lnDefined_abs_real]
    tauto
  · simp only [rule13_real_form, rule13, List.map_cons, List.map_nil]
    read_rule
    simp only [lnDefined_abs_real]
    tauto
  · simp only [rule13_real_form, rule13, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    read_rule
    ring

end OSR.Rubi.S7_5_1

module

public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.C7.S7_3_3.Stated3
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PolyLogShifted
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.RePolyLogArctanh
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: `(a + b arctanh(1/(c x)))^p/(d + e x)` for `p = 2` and `p = 3` -/

namespace OSR.Rubi.S7_3_3

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : Interp 𝕜} {P : PowerExt I}

/-- The derivative of `a + b arctanh(1/(c x))`, and the factors of `1 - c² x²`. -/
theorem hasDerivAt_arccoth_weight (ic : InvCalc I) {a b c t : 𝕜} (h0 : ¬c * t = 0) (h : I.fnDefined .arctanh (c * t)⁻¹) :
    HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)⁻¹) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t ∧ 1 + c * t ≠ 0 ∧ 1 - c * t ≠ 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_arccoth_scale ic h0 h
  refine ⟨((h2.const_mul b).const_add a).congr_deriv (by rw [show 1 + -1 * c ^ 2 * t ^ 2 = 1 - (c * t) ^ 2 by ring]), fun h => h1 ?_,
    fun h => h1 ?_⟩
  · linear_combination (1 - c * t) * h
  · linear_combination (1 + c * t) * h

omit [CharZero 𝕜] in
theorem linearRatio_eq (c d e v : 𝕜) : 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹ = linearRatio c d e v := by
  rw [linearRatio, mul_inv_rev]

/-- The two arguments of the logarithms are on the branch cut only on a line or a circle, or never. -/
theorem linearRatio_thin {E : Ext ℂ} {c d e t : ℂ} {F : ℂ → Prop} (c0 : c ≠ 0) (h3 : c * d + e ≠ 0) (hF : ∀ᶠ v in 𝓝 t, F v)
    (h1 : ∀ᶠ v in 𝓝 t, 1 + c * v ≠ 0) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, F v ∧ linearRatio c d e v ∈ Complex.slitPlane := by
  by_cases h4 : c * d - e = 0
  · refine (eventually_eventually_nhds.2 ((hF.and h1).mono fun v hv => ⟨hv.1, ?_⟩)).frequently
    rw [linearRatio_degenerate h3 h4 hv.2]
    exact Complex.one_mem_slitPlane
  · have hV : Varies t fun v => linearRatio c d e v :=
      ((Varies.moebius (a := d) (b := e) (c := 1) (d := c) (by intro h; exact h4 (by linear_combination -h)) h1).const_mul
        (c := 2 * c * (c * d + e)⁻¹) (by simp [c0, h3])).congr fun v => by rw [linearRatio]; ring
    exact ((Varies.frequently_slitPlane hV).and_eventually (eventually_eventually_nhds.2 hF)).mono fun s hs => hs.2.and hs.1

omit [CharZero 𝕜] in
theorem linearRatio_neg (c d e v : 𝕜) : 1 + -1 * 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹ = 1 + -linearRatio c d e v := by
  rw [← linearRatio_eq]
  ring

omit [CharZero 𝕜] in
theorem pow_minus_one (L : Laws I P) (z : 𝕜) : P.pow z (-1) = z⁻¹ := by simpa using L.pow.pow_int z (-1)

theorem minus_one_defined (L : Laws I P) (z : 𝕜) :
    ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) ↔ ¬z = 0 := by
  have h : (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) := by simp
  refine ⟨?_, fun hz => .inr (by rw [h]; exact L.pow.int_defined z _ hz)⟩
  rintro (⟨n, h1, h2⟩ | h1)
  · rw [toInt?_neg_one, Option.some_inj] at h1
    exact h2 (by omega)
  · exact L.pow.ne_zero _ _ h1

/-- The two logarithms and their polylogarithms have a value at `v`. -/
def LogsAt (S : 𝕜 → Prop) (D : Set 𝕜) (c d e v : 𝕜) : Prop :=
  (S (2 * (1 + c * v)⁻¹) ∧ 1 + -(2 * (1 + c * v)⁻¹) ∈ D) ∧ S (linearRatio c d e v) ∧ 1 + -linearRatio c d e v ∈ D

theorem polyLogPlane_of_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : 1 + -z ∈ Heads.polyLogPlane := by
  rcases h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

theorem one_add_ne_of_arccoth {E : Ext ℂ} {c v : ℂ} (h0 : ¬c * v = 0) (h : (Interp.complex.withExt E).fnDefined .arctanh (c * v)⁻¹) :
    1 + c * v ≠ 0 := fun h1 => by
  have h2 : 1 + (c * v)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero h.1
  exact h2 (by rw [show c * v = -1 by linear_combination h1]; norm_num)

/-- At a point near which the logarithms and the polylogarithms have a value. -/
theorem rule6_near (L : Laws I P) (ic : InvCalc I) {S : 𝕜 → Prop} {Li : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : PolyLogDescent I.ln S Li D)
    (hd : ∀ s z, I.ext.head ⟨"rubi1", "PolyLog"⟩ [s, z] = Li s z) (hD : ∀ s z, I.ext.headDefined ⟨"rubi1", "PolyLog"⟩ [s, z] ↔ z ∈ D)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule6.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule6.body ∧ LogsAt S D (env "c") (env "d") (env "e") v) :
    ∃ (A : 𝕜 → 𝕜) (A' : 𝕜), HasDerivAt A A' t ∧ val I P (Function.update env "x" t) rule6.body = A' ∧
      ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule6.result ∧ val I P (Function.update env "x" v) rule6.result = A v := by
  simp only [rule6] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hd, hD, pow_minus_one L, minus_one_defined L]
  obtain ⟨k0, e0⟩ := hc
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hF.self_of_nhds
  have q0 : ¬env "c" * t = 0 := by tauto
  obtain ⟨hA, n1, n2⟩ := hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)
  refine ⟨_, _, pl.square_over_linear I hA (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 g2 g3 g4, rfl, hF.mono fun v hv => ?_⟩
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hv
  have q0 : ¬env "c" * v = 0 := by tauto
  have n1 := (hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)).2.1
  have s1 := hS _ g1
  have s3 := hS _ g3
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  rw [linearRatio_neg, linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

theorem rule6_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule6.conditions rule6.body
    rule6.offCutComplex := by
  have key : ∀ env : String → ℂ, ∀ v, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) rule6.body →
      env "c" ≠ 0 ∧ 1 + env "c" * v ≠ 0 := fun env v hv => by
    replace hv := ((Laws.complexWith E).read _ _).2.1 hv
    simp only [rule6] at hv
    read_rule at hv
    have q0 : ¬env "c" * v = 0 := by tauto
    exact ⟨left_ne_zero_of_mul q0, one_add_ne_of_arccoth q0 (by tauto)⟩
  refine cutThin_cons (cutThin_cons cutThin_nil fun env hc t hF => ?_) fun env hc t hF => ?_
  · have hF' := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have hc := (Laws.complexWith E).conds hc
    simp only [rule6] at hc
    read_rule at hc
    refine (linearRatio_thin (E := E) (d := env "d") (e := env "e") k.self_of_nhds.1 hc.1 (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedF_cutAway_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero hc.1 hv.1.2.2
    refine ⟨((Laws.complexWith E).read _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((Laws.complexWith E).read _ _).1]
    read_rule
    rw [linearRatio_eq]
    exact hv.2
  · have hF' := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have c0 := k.self_of_nhds.1
    refine (linearRatio_thin (E := E) (d := 1) (e := 0) c0 (by simpa using c0) (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedF_cutAway_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 := hv.1.2.2
    refine ⟨((Laws.complexWith E).read _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((Laws.complexWith E).read _ _).1]
    read_rule
    rw [← linearRatio_one c0]
    exact hv.2

/-- Off the branch cuts of the two logarithms. -/
theorem rule6_v2fractional_complex : CRule.HoldsFX rule6.heads rule6 .complex :=
  holdsFX_offCut_near (by decide) polyLog_supported_complex (fun E _ => rule6_thin E) fun E hE env hc t hF =>
    rule6_near (Laws.offLog E) (invCalc_offLog E) (((PolyLogCalc.offLog hE).toDescent (S := (· ∈ Complex.slitPlane)) (.inr (by simp))
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)) (PolyLogCalc.offLog hE).head (PolyLogCalc.offLog hE).dom
      (fun _ hz => hz) hc (hF.mono fun v hv => ⟨hv.1, by
        have h := hv.2
        simp only [rule6, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
        read_rule at h
        rw [linearRatio_eq] at h
        exact ⟨⟨h.1, polyLogPlane_of_slitPlane h.1⟩, h.2, polyLogPlane_of_slitPlane h.2⟩⟩)

/-- `rule6` over ℝ with `ln|u|` and the real part of `PolyLog[n, 1 - u]`. -/
def rule6_real_form : CRule := {rule6 with
  id := rule6.id ++ "_real_form"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))}

noncomputable def rule6_real_form.heads : List OSR.HeadSem := [OSR.Heads.rePolyLog]

theorem rule6_real_form_v2fractional_real : CRule.HoldsFX rule6_real_form.heads rule6_real_form .real := by
  refine ⟨by simp [Supported, rule6_real_form.heads, Heads.rePolyLog], fun E hE => (Laws.realWith E).antideriv_near fun env hc t hF => ?_⟩
  have rl := readsRePolyLog (by simp [rule6_real_form.heads]) hE
  have ic := InvCalc.realWith E
  simp only [rule6_real_form, rule6] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [rl.head, rl.dom, absDefined_real, ln_abs_real, lnDefined_abs_real, pow_minus_one (Laws.realWith E), minus_one_defined (Laws.realWith E)]
  obtain ⟨k0, e0⟩ := hc
  have key : ∀ᶠ v in 𝓝 t, (¬env "c" * v = 0 ∧ (Interp.real.withExt E).fnDefined .arctanh (env "c" * v)⁻¹) ∧ 1 + env "c" * v ≠ 0 ∧
      1 - env "c" * v ≠ 0 ∧ 2 * (1 + env "c" * v)⁻¹ ≠ 0 ∧ linearRatio (env "c") (env "d") (env "e") v ≠ 0 := hF.mono fun v hv => by
    have q0 : ¬env "c" * v = 0 := by tauto
    have hf : (Interp.real.withExt E).fnDefined .arctanh (env "c" * v)⁻¹ := by tauto
    have hy : ¬env "d" + env "e" * v = 0 := by tauto
    obtain ⟨-, n1, n2⟩ := hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf
    exact ⟨⟨q0, hf⟩, n1, n2, mul_ne_zero two_ne_zero (inv_ne_zero n1), mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (left_ne_zero_of_mul q0)) hy) (mul_ne_zero (inv_ne_zero n1) (inv_ne_zero k0))⟩
  have ne1 : ∀ {z : ℝ}, z ≠ 0 → 1 + -z ≠ 1 := fun h h1 => h (by linear_combination -h1)
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := key.self_of_nhds
  refine ⟨_, _, polyLogDescent_re.square_over_linear (Interp.real.withExt E) (hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf).1
    (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 (ne1 g1) g3 (ne1 g3), rfl, key.mono fun v hv => ?_⟩
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := hv
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  have d1 := ne1 g1
  have d3 := ne1 g3
  rw [linearRatio_neg, linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

/-- At a point near which the logarithms and the polylogarithms have a value. -/
theorem rule8_near (L : Laws I P) (ic : InvCalc I) {S : 𝕜 → Prop} {Li : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : PolyLogDescent I.ln S Li D)
    (hd : ∀ s z, I.ext.head ⟨"rubi1", "PolyLog"⟩ [s, z] = Li s z) (hD : ∀ s z, I.ext.headDefined ⟨"rubi1", "PolyLog"⟩ [s, z] ↔ z ∈ D)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc : Conds I P env rule8.conditions)
    (hF : ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule8.body ∧ LogsAt S D (env "c") (env "d") (env "e") v) :
    ∃ (A : 𝕜 → 𝕜) (A' : 𝕜), HasDerivAt A A' t ∧ val I P (Function.update env "x" t) rule8.body = A' ∧
      ∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) rule8.result ∧ val I P (Function.update env "x" v) rule8.result = A v := by
  simp only [rule8] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hd, hD, pow_minus_one L, minus_one_defined L]
  obtain ⟨k0, e0⟩ := hc
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hF.self_of_nhds
  have q0 : ¬env "c" * t = 0 := by tauto
  obtain ⟨hA, n1, n2⟩ := hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)
  refine ⟨_, _, pl.cube_over_linear I hA (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 g2 g3 g4, rfl, hF.mono fun v hv => ?_⟩
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hv
  have q0 : ¬env "c" * v = 0 := by tauto
  have n1 := (hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)).2.1
  have s1 := hS _ g1
  have s3 := hS _ g3
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  rw [linearRatio_neg, linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

theorem rule8_thin (E : Ext ℂ) : CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x" rule8.conditions rule8.body
    rule8.offCutComplex := by
  have key : ∀ env : String → ℂ, ∀ v, DefinedF (Interp.complex.withExt E) (PowerExt.complexWith E) (Function.update env "x" v) rule8.body →
      env "c" ≠ 0 ∧ 1 + env "c" * v ≠ 0 := fun env v hv => by
    replace hv := ((Laws.complexWith E).read _ _).2.1 hv
    simp only [rule8] at hv
    read_rule at hv
    have q0 : ¬env "c" * v = 0 := by tauto
    exact ⟨left_ne_zero_of_mul q0, one_add_ne_of_arccoth q0 (by tauto)⟩
  refine cutThin_cons (cutThin_cons cutThin_nil fun env hc t hF => ?_) fun env hc t hF => ?_
  · have hF' := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have hc := (Laws.complexWith E).conds hc
    simp only [rule8] at hc
    read_rule at hc
    refine (linearRatio_thin (E := E) (d := env "d") (e := env "e") k.self_of_nhds.1 hc.1 (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedF_cutAway_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero hc.1 hv.1.2.2
    refine ⟨((Laws.complexWith E).read _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((Laws.complexWith E).read _ _).1]
    read_rule
    rw [linearRatio_eq]
    exact hv.2
  · have hF' := hF.mono fun v hv => (definedF_cutAway_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have c0 := k.self_of_nhds.1
    refine (linearRatio_thin (E := E) (d := 1) (e := 0) c0 (by simpa using c0) (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedF_cutAway_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 := hv.1.2.2
    refine ⟨((Laws.complexWith E).read _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((Laws.complexWith E).read _ _).1]
    read_rule
    rw [← linearRatio_one c0]
    exact hv.2

/-- Off the branch cuts of the two logarithms. -/
theorem rule8_v2fractional_complex : CRule.HoldsFX rule8.heads rule8 .complex :=
  holdsFX_offCut_near (by decide) polyLog_supported_complex (fun E _ => rule8_thin E) fun E hE env hc t hF =>
    rule8_near (Laws.offLog E) (invCalc_offLog E) (((PolyLogCalc.offLog hE).toDescent (S := (· ∈ Complex.slitPlane)) (.inr (by simp))
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)) (PolyLogCalc.offLog hE).head (PolyLogCalc.offLog hE).dom
      (fun _ hz => hz) hc (hF.mono fun v hv => ⟨hv.1, by
        have h := hv.2
        simp only [rule8, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
        read_rule at h
        rw [linearRatio_eq] at h
        exact ⟨⟨h.1, polyLogPlane_of_slitPlane h.1⟩, h.2, polyLogPlane_of_slitPlane h.2⟩⟩)

/-- `rule8` over ℝ with `ln|u|` and the real part of `PolyLog[n, 1 - u]`. -/
def rule8_real_form : CRule := {rule8 with
  id := rule8.id ++ "_real_form"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 3))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 3)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1)))))}

noncomputable def rule8_real_form.heads : List OSR.HeadSem := [OSR.Heads.rePolyLog]

theorem rule8_real_form_v2fractional_real : CRule.HoldsFX rule8_real_form.heads rule8_real_form .real := by
  refine ⟨by simp [Supported, rule8_real_form.heads, Heads.rePolyLog], fun E hE => (Laws.realWith E).antideriv_near fun env hc t hF => ?_⟩
  have rl := readsRePolyLog (by simp [rule8_real_form.heads]) hE
  have ic := InvCalc.realWith E
  simp only [rule8_real_form, rule8] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [rl.head, rl.dom, absDefined_real, ln_abs_real, lnDefined_abs_real, pow_minus_one (Laws.realWith E), minus_one_defined (Laws.realWith E)]
  obtain ⟨k0, e0⟩ := hc
  have key : ∀ᶠ v in 𝓝 t, (¬env "c" * v = 0 ∧ (Interp.real.withExt E).fnDefined .arctanh (env "c" * v)⁻¹) ∧ 1 + env "c" * v ≠ 0 ∧
      1 - env "c" * v ≠ 0 ∧ 2 * (1 + env "c" * v)⁻¹ ≠ 0 ∧ linearRatio (env "c") (env "d") (env "e") v ≠ 0 := hF.mono fun v hv => by
    have q0 : ¬env "c" * v = 0 := by tauto
    have hf : (Interp.real.withExt E).fnDefined .arctanh (env "c" * v)⁻¹ := by tauto
    have hy : ¬env "d" + env "e" * v = 0 := by tauto
    obtain ⟨-, n1, n2⟩ := hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf
    exact ⟨⟨q0, hf⟩, n1, n2, mul_ne_zero two_ne_zero (inv_ne_zero n1), mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (left_ne_zero_of_mul q0)) hy) (mul_ne_zero (inv_ne_zero n1) (inv_ne_zero k0))⟩
  have ne1 : ∀ {z : ℝ}, z ≠ 0 → 1 + -z ≠ 1 := fun h h1 => h (by linear_combination -h1)
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := key.self_of_nhds
  refine ⟨_, _, polyLogDescent_re.cube_over_linear (Interp.real.withExt E) (hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf).1
    (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 (ne1 g1) g3 (ne1 g3), rfl, key.mono fun v hv => ?_⟩
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := hv
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  have d1 := ne1 g1
  have d3 := ne1 g3
  rw [linearRatio_neg, linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

end OSR.Rubi.S7_3_3

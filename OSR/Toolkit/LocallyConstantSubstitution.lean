module

public import OSR.Toolkit.LocallyConstantBases
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.ConstantFactor
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PowerWeight

@[expose] public section

/-!
# Substitutions with a locally constant factor

`Laws.slope_subst` is `Laws.slope_bases` for a rule `∫ F dx = C (∫ H dy)[y = g(x)]`: the logarithmic
derivative of the factor `C` is zero, and `C H(g(x)) g'(x)` is the integrand.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- **A substitution with a locally constant factor.** `H` needs a value at `g(x)` only, if the
integrand or `g'(x)` is not zero. -/
theorem Laws.slope_subst {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (hM : OpenMaps 𝕜) {cs : List Cond} {F F' C H g : Expr} {n : String} {zs : List (Expr × Expr)}
    (hB : Bases I P cs F F' zs) (l g' : Expr) (hl : slopeE C = some l)
    (hg : derivE "x" [] g = some g') (hn : (decide (n ≠ "x") && holeFree [n] C) = true)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, Dom I P (Function.update env "x" v) F) →
      (∀ z ∈ zs, P.powDefined (val I P (Function.update env "x" x) z.1)
        (val I P (Function.update env "x" x) z.2)) →
        (Dom I P (Function.update env "x" x) g ∧ Smooth I P "x" (Function.update env "x" x) g ∧
          ExpSmooth I P "x" (Function.update env "x" x) g) ∧
        Dom I P (Function.update env "x" (val I P (Function.update env "x" x) g)) H ∧
        SlopeOk I P (Function.update env "x" x) C ∧
        val I P (Function.update env "x" x) l = 0 ∧
        val I P (Function.update env "x" x) C *
          (val I P (Function.update env "x" (val I P (Function.update env "x" x) g)) H *
            val I P (Function.update env "x" x) g') = val I P (Function.update env "x" x) F ∧
        (val I P (Function.update env "x" x) F ≠ 0 ∨ val I P (Function.update env "x" x) g' ≠ 0 ∨
          ∀ᶠ w in 𝓝 (val I P (Function.update env "x" x) g),
            Dom I P (Function.update env "x" w) H)) :
    AntiderivSubstHoldsF I P "x" cs F' (.app2 .mul C (.var n)) [(n, H)] [(n, g)] := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
  refine L.subst_near fun env hc t hF => ?_
  have h1 := hF.eventually_nhds.mono fun v hv =>
    have hb := hB env hc v hv
    h env hc v hb.1 hb.2.2
  have h0 := h1.self_of_nhds
  have hd : ∀ᶠ v in 𝓝 t, HasDerivAt (fun v => val I P (Function.update env "x" v) g)
      (val I P (Function.update env "x" v) g') v := h1.mono fun v hv => by
    have := (L.derivE_spec (holes := []) env (fun _ _ => 0) v (Function.update_self ..)
      (fun n hn _ => Function.update_of_ne hn _ _) (by simp) g g' hg hv.1.1 hv.1.2.1 hv.1.2.2).1
    simpa only [recEnv, List.not_mem_nil, ite_false] using this
  have hC : ∀ᶠ v in 𝓝 t, val I P (Function.update env "x" v) C =
      val I P (Function.update env "x" t) C :=
    eventually_const_of_deriv (h1.mono fun v hv => by
      obtain ⟨-, h6⟩ := slopeE_spec L C l hl hv.2.2.1
      have := h6.deriv
      rw [hv.2.2.2.1, zero_mul] at this
      simpa only [Function.update_idem, Function.update_self] using this)
  refine ⟨fun v => val I P (Function.update env "x" v) g, val I P (Function.update env "x" t) g',
    val I P (Function.update env "x" t) C, hd.self_of_nhds, h1.mono fun v hv => hv.1.1,
    fun _ => rfl, ?_, ?_, ?_⟩
  · have key : val I P (Function.update env "x" t) g' ≠ 0 →
        ∀ᶠ w in 𝓝 (val I P (Function.update env "x" t) g), Dom I P (Function.update env "x" w) H :=
        fun h2 =>
      hM _ _ t (hd.mono fun v hv => hv.differentiableAt) hd.self_of_nhds h2
        (mem_map.2 (h1.mono fun v hv => hv.2.1))
    rcases h0.2.2.2.2.2 with h2 | h2 | h2
    · exact key fun h3 => h2 (by rw [← h0.2.2.2.2.1, h3, mul_zero, mul_zero])
    · exact key h2
    · exact h2
  · rw [(hB env hc t hF).2.1]
    exact h0.2.2.2.2.1.symm
  · filter_upwards [h1, hC] with v hv hv' Φ
    obtain ⟨h5, -⟩ := slopeE_spec L C l hl hv.2.2.1
    have e1 := L.read_mul_hole hn env
      (fun k _ => Φ k (val I P (Function.update env "x" v) g)) v
    refine ⟨(L.read _ _).2.1 (e1.2 h5), ?_⟩
    rw [← hv', ← (L.read _ _).1]
    exact e1.1

/-- Away from the zeros of `ps`, in every interpretation. -/
theorem Laws.bases_away {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    (cs : List Cond) (F : Expr) (ps : List Expr) :
    Bases I P cs F (away F ps) (ps.map fun p => (p, .int 0)) := by
  intro env _ x hF
  have h1 := fun v => definedF_away I P (Function.update env "x" v) F ps
  refine ⟨hF.mono fun v hv => (L.read _ _).2.1 ((h1 v).1 ((L.read _ _).2.2 hv)).1, ?_, ?_⟩
  · rw [← (L.read _ _).1, ← (L.read _ _).1, evalF_away]
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have := (((h1 x).1 ((L.read _ _).2.2 hF.self_of_nhds)).2 p hp).2
    rw [(L.read _ _).1] at this
    have := L.pow.int_defined _ 0 this
    simpa [val] using this

/-- The zeros of `e` are isolated, if the derivative `e'` is not zero there. -/
theorem Laws.isolated_zeros {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {cs : List Cond} {F e : Expr} (e' : Expr) (he : derivE "x" [] e = some e')
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜, Dom I P (Function.update env "x" x) F →
      Dom I P (Function.update env "x" x) e ∧ Smooth I P "x" (Function.update env "x" x) e ∧
        ExpSmooth I P "x" (Function.update env "x" x) e ∧
        (val I P (Function.update env "x" x) e = 0 → val I P (Function.update env "x" x) e' ≠ 0)) :
    ExcludedIsolatedF I P "x" cs F [e] := by
  intro env hc t hF e₁ h₁
  obtain rfl := List.mem_singleton.1 h₁
  obtain ⟨h2, h3, h4, h5⟩ := h env (L.conds hc) t
    ((L.read _ _).2.1 hF.self_of_nhds)
  obtain ⟨h6, h7⟩ := L.derivE_spec (holes := []) env (fun _ _ => 0) t (Function.update_self ..)
    (fun n hn _ => Function.update_of_ne hn _ _) (by simp) e₁ e' he h2 h3 h4
  simp only [recEnv, List.not_mem_nil, ite_false] at h6 h7
  have h8 : ∀ᶠ v in 𝓝[≠] t, val I P (Function.update env "x" v) e₁ ≠ 0 := by
    by_cases h0 : val I P (Function.update env "x" t) e₁ = 0
    · simpa [h0] using h6.eventually_ne (c := 0) (h5 h0)
    · exact nhdsWithin_le_nhds (h6.continuousAt.eventually_ne h0)
  filter_upwards [h8, nhdsWithin_le_nhds h7] with v hv hv'
  exact ⟨(L.read _ _).2.2 hv', by rwa [(L.read _ _).1]⟩

/-- The zeros of `e` are isolated, if they are zeros of an expression whose zeros are. -/
theorem Laws.isolated_of_zeros {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}
    (L : Laws I P) {cs : List Cond} {F e w : Expr} (hw : ExcludedIsolatedF I P "x" cs F [w])
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ x : 𝕜, Dom I P (Function.update env "x" x) F →
      Dom I P (Function.update env "x" x) e ∧ (val I P (Function.update env "x" x) e = 0 →
        val I P (Function.update env "x" x) w = 0)) :
    ExcludedIsolatedF I P "x" cs F [e] := by
  intro env hc t hF e₁ h₁
  obtain rfl := List.mem_singleton.1 h₁
  filter_upwards [hw env hc t hF w (List.mem_singleton_self _), nhdsWithin_le_nhds hF] with v h2 h3
  obtain ⟨h4, h5⟩ := h env (L.conds hc) v ((L.read _ _).2.1 h3)
  refine ⟨(L.read _ _).2.2 h4, fun h6 => h2.2 ?_⟩
  rw [(L.read _ _).1] at h6 ⊢
  exact h5 h6

/-- A substitution rule that leaves out the zeros of `p`. -/
theorem holdsFX_excluded_subst {hs : List HeadSem} {r : CRule} {p : Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.excluded = [p])
    (h : ∀ {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I}, Laws I P → OpenMaps 𝕜 →
      ExcludedIsolatedF I P "x" r.conditions r.body [p] ∧
        AntiderivSubstHoldsF I P "x" r.conditions (away r.body [p]) r.result r.integrals
          r.substs) :
    (Supported HeadSem.real hs → r.offCutReal = [] → CRule.HoldsFX hs r .real) ∧
      (Supported HeadSem.complex hs → r.offCutComplex = [] → CRule.HoldsFX hs r .complex) := by
  obtain ⟨h1, h2, h3⟩ := hr
  refine ⟨fun hsup h4 => ⟨hsup, fun E _ => ?_⟩, fun hsup h4 => ⟨hsup, fun E _ => ?_⟩⟩
  · rw [h4]
    simp only [CRule.HoldsOffCutF, CRule.HoldsShapeF, CRule.HoldsShapeOfF, h1, h2, h3]
    exact h (Laws.realWith E) openMaps_real
  · rw [h4]
    simp only [CRule.HoldsOffCutF, CRule.HoldsShapeF, CRule.HoldsShapeOfF, h1, h2, h3]
    exact h (Laws.complexWith E) openMaps_complex

/-- `holdsFX_bases` for a rule with a substitution. -/
theorem holdsFX_bases_subst {hs : List HeadSem} {r : CRule} {e : Expr} {es : List Expr}
    (hr : r.shape = .antiderivSubst ∧ r.x = "x" ∧ r.offCutComplex = e :: es ∧ r.excluded = [])
    (hsup : Supported HeadSem.complex hs)
    (hthin : ∀ E : Ext ℂ, CutThin (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions r.body (e :: es))
    (h : ∀ E : Ext ℂ, AntiderivSubstHoldsF (Interp.complex.withExt E) (PowerExt.complexWith E) "x"
      r.conditions (away (cutAway r.body (e :: es)) []) r.result r.integrals r.substs) :
    CRule.HoldsFX hs r .complex := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  refine ⟨hsup, fun E _ => ?_⟩
  rw [h3]
  refine ⟨by rw [h2]; exact hthin E, ?_⟩
  have := h E
  simp only [CRule.HoldsShapeF, CRule.HoldsShapeOfF, CRule.offCut, h1, h2, h4]
  exact this

end OSR.Toolkit

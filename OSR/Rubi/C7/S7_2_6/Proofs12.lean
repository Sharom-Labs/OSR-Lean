module

public import OSR.HeadSemantics
public import OSR.Rubi.C7.S7_2_6.Proofs10
public import OSR.Rubi.C7.S7_2_6.Stated2
public import OSR.Toolkit.ArccoshOfFunction
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.SharedTwoIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.6: `∫ v (a + b arccosh(u))` over ℝ, for functions `u` and `v` -/

namespace OSR.Rubi.S7_2_6

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rule24` over ℝ, for a differentiable `u` that is constant on no interval, off the points with `u = 1`. -/
def rule24_nonconstant : CRule := {rule24 with
  id := rule24.id ++ "_nonconstant"
  conditions := rule24.conditions ++ innerConds (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU))
  offCutReal := [innerSubOne]}

/-- The heads `rule24_nonconstant` uses. -/
noncomputable def rule24_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem rule24_nonconstant_read {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (env : String → 𝕜) (v : 𝕜)
    (h : DefinedF I P (Function.update env "x" v) rule24_nonconstant.body) :
    Defined I (Function.update env "x" v) (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU)) := by
  simp [rule24_nonconstant, rule24, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
  simp [Defined, DefinedArgs, eval, evalArgs]
  tauto

theorem rule24_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real rule24_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" rule24_nonconstant.conditions rule24_nonconstant.body [innerSubOne] :=
  cutThin_arccoshU_real (by decide) (readsDifferentiable_real (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule24_nonconstant.heads]) hE)
    rule24_nonconstant_read fun _ h => List.mem_append_right _ h

theorem rule24_nonconstant_by_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hc' : CoshCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env rule24_nonconstant.body ∧ -1 + I.ext.fn "u" [env "x"] ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env rule24_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" rule24_nonconstant.conditions F rule24_nonconstant.result rule24_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => arccoshU_defined ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => rule24_nonconstant_read env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬I.root (-1 + I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne r1 hS) (L.root_ne r2 r3)
  have hW : HasDerivAt (fun v => I.fn .arccosh (I.ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [rule24_nonconstant, rule24] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem rule24_nonconstant_v2fractional_real : CRule.HoldsFX rule24_nonconstant.heads rule24_nonconstant .real :=
  ⟨by simp [Supported, rule24_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol],
    fun E hE => ⟨(rule24_nonconstant_thin_real hE).covers,
    rule24_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (readsDerivative_real (by simp [rule24_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [rule24_nonconstant.heads]) hE) (readsNonconstant_real (by simp [rule24_nonconstant.heads]) hE)
      (fun _ h => arccoshU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem rule24_nonconstant_offCutThin_real : rule24_nonconstant.OffCutThinReal rule24_nonconstant.heads := fun _ hE => rule24_nonconstant_thin_real hE

/-- `listRule26` over ℝ, for a differentiable `u` that is constant on no interval, off the points with `u = 1`. -/
def listRule26_nonconstant : CRule := {listRule26 with
  id := listRule26.id ++ "_nonconstant"
  conditions := listRule26.conditions ++ innerConds (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU))
  offCutReal := [innerSubOne]}

/-- The heads `listRule26_nonconstant` uses. -/
noncomputable def listRule26_nonconstant.heads : List OSR.HeadSem := [OSR.Heads.derivative, OSR.Heads.differentiable, OSR.Heads.nonconstant]

theorem listRule26_nonconstant_read {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (env : String → 𝕜) (v : 𝕜)
    (h : DefinedF I P (Function.update env "x" v) listRule26_nonconstant.body) :
    Defined I (Function.update env "x" v) (.app2 .mul (.fn "v" (.args [.var "x"])) (.app1 .arccosh innerU)) := by
  simp [listRule26_nonconstant, listRule26, DefinedF, DefinedArgsF, evalF, evalArgsF] at h
  simp [Defined, DefinedArgs, eval, evalArgs]
  tauto

theorem listRule26_nonconstant_thin_real {E : Ext ℝ} (hE : E.Admits HeadSem.real listRule26_nonconstant.heads) :
    CutThin (Interp.real.withExt E) (PowerExt.realWith E) "x" listRule26_nonconstant.conditions listRule26_nonconstant.body [innerSubOne] :=
  cutThin_arccoshU_real (by decide) (readsDifferentiable_real (by simp [listRule26_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule26_nonconstant.heads]) hE)
    listRule26_nonconstant_read fun _ h => List.mem_append_right _ h

theorem listRule26_nonconstant_by_parts {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P) (hc' : CoshCalc I)
    (rd : ReadsDerivative I) (dd : ReadsDifferentiable I) (dn : ReadsNonconstant I) {F : Expr}
    (hD : ∀ env, DefinedF I P env F → DefinedF I P env listRule26_nonconstant.body ∧ -1 + I.ext.fn "u" [env "x"] ≠ 0)
    (hV : ∀ env, evalF I P env F = evalF I P env listRule26_nonconstant.body) :
    AntiderivSharedHoldsF I P "x" listRule26_nonconstant.conditions F listRule26_nonconstant.result listRule26_nonconstant.integrals := by
  refine L.shared_two fun env hc t hF => ?_
  replace hc := L.of_conds hc
  have hS := (hD _ ((L.read _ _).2.2 hF.self_of_nhds)).2
  replace hF := hF.mono fun v hv => (hD _ ((L.read _ _).2.2 hv)).1
  have hu := hF.mono fun v hv => arccoshU_defined ((definedF_within _ (by decide)).1 hv)
  have ht := (L.read _ _).2.1 hF.self_of_nhds
  rw [← (L.read _ F).1, hV, (L.read _ _).1]
  simp only [Function.update_self] at hS
  obtain ⟨D, -⟩ := innerConds_facts L.pow dd dn (fun c h => hc c (List.mem_append_right _ h)) (hu.mono fun _ h => h.1) (hF.mono fun v hv => listRule26_nonconstant_read env v hv)
  obtain ⟨m1, m2⟩ := rd.at (hu.mono fun _ h => h.1) D.self_of_nhds
  obtain ⟨m3, m4⟩ := m1
  obtain ⟨u1, hf⟩ := hu.self_of_nhds
  obtain ⟨r1, r2, r3⟩ := hc'.root _ hf
  have h0 : ¬I.root (-1 + I.ext.fn "u" [t]) 2 * I.root (1 + I.ext.fn "u" [t]) 2 = 0 := mul_ne_zero (L.root_ne r1 hS) (L.root_ne r2 r3)
  have hW : HasDerivAt (fun v => I.fn .arccosh (I.ext.fn "u" [v])) _ t := (hc'.arccosh _ hf hS).comp t m2
  simp only [listRule26_nonconstant, listRule26] at ht ⊢
  read_rule at ht ⊢
  refine ⟨fun v => env "a" + env "b" * I.fn .arccosh (I.ext.fn "u" [v]), fun _ => -1 * env "b", _, fun v y z => ?_,
    (hW.const_mul (env "b")).const_add (env "a"), hasDerivAt_const _ _, ?_, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    ring
  rotate_right
  · intros
    beta_reduce
    rw [mul_inv]
    ring
  all_goals repeat' first | assumption | apply And.intro | tauto | ring1

theorem listRule26_nonconstant_v2fractional_real : CRule.HoldsFX listRule26_nonconstant.heads listRule26_nonconstant .real :=
  ⟨by simp [Supported, listRule26_nonconstant.heads, Heads.derivative, Heads.differentiable, Heads.nonconstant, Heads.nonconstantSymbol],
    fun E hE => ⟨(listRule26_nonconstant_thin_real hE).covers,
    listRule26_nonconstant_by_parts (.realWith E) (CoshCalc.realWith E) (readsDerivative_real (by simp [listRule26_nonconstant.heads]) hE)
      (readsDifferentiable_real (by simp [listRule26_nonconstant.heads]) hE) (readsNonconstant_real (by simp [listRule26_nonconstant.heads]) hE)
      (fun _ h => arccoshU_offCut_real h) fun _ => evalF_cutAway _ _⟩⟩

/-- No interval is left out. -/
theorem listRule26_nonconstant_offCutThin_real : listRule26_nonconstant.OffCutThinReal listRule26_nonconstant.heads := fun _ hE => listRule26_nonconstant_thin_real hE

end OSR.Rubi.S7_2_6

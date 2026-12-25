module

public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-!
# Substitution at a point where the new variable has the derivative 0

`Laws.subst_flat` needs a value of the new integrand near `y(t)`, where `Laws.subst_local` needs `y'(t) ≠ 0`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `Laws.subst_local` where `y'` may be `0` at `t`; the new integrand then needs a value near `y(t)`. -/
theorem Laws.subst_flat {𝕜 : Type} [RCLike 𝕜] {I : Interp 𝕜} {P : PowerExt I} (L : Laws I P)
    {F F' κe H g : Expr} {n : String} {cs : List Cond} (Q : (String → 𝕜) → Prop)
    (hn : n ≠ "x" ∧ (κe.varList.all fun k => decide (k ≠ n)) = true)
    (hF' : ∀ ρ, DefinedF I P ρ F' → Dom I P ρ F ∧ Q ρ) (hv : ∀ ρ, evalF I P ρ F' = val I P ρ F)
    (h : ∀ env : String → 𝕜, Conds I P env cs → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) F ∧ Q (Function.update env "x" v)) →
      ∃ C y' : 𝕜, (∀ᶠ v in 𝓝 t, Dom I P (Function.update env "x" v) g ∧
          Dom I P (Function.update env "x" v) κe ∧ val I P (Function.update env "x" v) κe = C) ∧
        HasDerivAt (fun w => val I P (Function.update env "x" w) g) y' t ∧
        (∀ᶠ u in 𝓝 (val I P (Function.update env "x" t) g), Dom I P (Function.update env "x" u) H) ∧
        val I P (Function.update env "x" t) F =
          C * (val I P (Function.update env "x" (val I P (Function.update env "x" t) g)) H * y')) :
    AntiderivSubstHoldsF I P "x" cs F' (.app2 .mul κe (.var n)) [(n, H)] [(n, g)] := by
  intro env hc t hF
  obtain ⟨C, y', h1, hy, hH, e⟩ := h env (L.conds hc) t (hF.mono fun v hv => hF' _ hv)
  have hat : ∀ v, substAtF I P env [(n, g)] "x" n v = val I P (Function.update env "x" v) g := fun v => by
    simpa [substAtF] using (L.read _ _).1
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨h1.mono fun v hv g₁ hg => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using hg
      exact (L.read _ _).2.2 hv.1
    · rw [hat]
      exact hH.mono fun u hu => (L.read _ _).2.2 hu
  · have r : ∀ v, _ := fun v =>
      L.val_congr (ρ := substEnvF I P env [n] [(n, g)] Φ "x" v) (ρ' := Function.update env "x" v) κe fun k hk => by
        by_cases k1 : k = "x"
        · subst k1; simp [substEnvF]
        · have k2 := of_decide_eq_true (List.all_eq_true.1 hn.2 k hk)
          simp [substEnvF, k1, k2]
    refine ⟨h1.mono fun v hv => ⟨(L.read _ _).2.2 ((r v).2.2 hv.2.1), trivial⟩, ?_⟩
    have hΦ := hΦ (n, H) (by simp)
    rw [hat, (L.read _ _).1] at hΦ
    have := (hΦ.comp t hy).const_mul C
    rw [hv, e]
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [h1] with v hv
    have hN' : substEnvF I P env [n] [(n, g)] Φ "x" v n = Φ n (val I P (Function.update env "x" v) g) := by
      simp only [substEnvF, Function.update_of_ne hn.1, List.mem_singleton, ite_true, hat]
    change evalF I P (substEnvF I P env [n] _ Φ "x" v) κe * substEnvF I P env [n] _ Φ "x" v n = _
    rw [hN', (L.read _ _).1, (r v).1, hv.2.2]
    rfl

end OSR.Toolkit

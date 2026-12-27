module

public import OSR.SymbolicDerivative.Laws
import OSR.Rewrite

@[expose] public section

/-! # The value of an expression has the value of its derivative as strict derivative. -/

namespace OSR.SymbolicDerivative
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable {I : FieldInterpretation 𝕜}

/-- An expression free of `x` does not depend on its value. -/
theorem eval_update_free (env : String → 𝕜) {x : String} {e : Expr} (h : x ∉ e.varList)
    (v w : 𝕜) : eval I (Function.update env x v) e = eval I (Function.update env x w) e :=
  Calculus.eval_congr I e fun n hn => by
    have : n ≠ x := fun h' => h (h' ▸ hn)
    simp [Function.update, this]

/-- **Soundness of `derivativeExpr`.** -/
theorem hasStrictDerivAt_eval (C : DerivativeLaws I) (x : String) (env : String → 𝕜) (t : 𝕜) :
    ∀ e : Expr, IsDifferentiable C x (Function.update env x t) e →
      HasStrictDerivAt (fun v => eval I (Function.update env x v) e)
        (eval I (Function.update env x t) (derivativeExpr x e)) t := by
  intro e
  induction e with
  | var n =>
    intro _
    by_cases hn : n = x
    · subst hn
      have hf : (fun v => eval I (Function.update env n v) (.var n)) = fun v => v := by
        funext v; simp [eval]
      rw [hf]
      convert hasStrictDerivAt_id t using 1
      all_goals first | rfl | simp [derivativeExpr, eval]
    · have hf : (fun v => eval I (Function.update env x v) (.var n)) = fun _ => env n := by
        funext v; simp [eval, Function.update, hn]
      rw [hf]
      simpa [eval, derivativeExpr, hn] using hasStrictDerivAt_const t (env n)
  | int z =>
    intro _
    simpa [eval, derivativeExpr] using hasStrictDerivAt_const t (z : 𝕜)
  | const c =>
    intro _
    cases c
    simpa [eval, derivativeExpr] using hasStrictDerivAt_const t I.pi
  | app1 o a ih =>
    intro h
    cases o
    case neg => exact (ih h).neg
    case sin => exact (C.sin _).comp t (ih h)
    case cos => exact (C.cos _).comp t (ih h)
    case exp => exact (C.exp _).comp t (ih h)
    case ln =>
      have hm1 : I.toInt? (((-1 : ℤ)) : 𝕜) = some (-1) := FieldInterpretation.toInt?_cast I (-1)
      convert (C.ln _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval]
        simp only [hm1, zpow_neg_one]
    case sinh => exact (C.sinh _).comp t (ih h)
    case cosh => exact (C.cosh _).comp t (ih h)
    case tan =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.tan _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case arctan =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.arctan _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case arcsin =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.asin _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case arccos =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.acos _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case sec =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.sec _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2]
    case csc =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.csc _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2]
    case cot =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.cot _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case tanh =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.tanh _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case sech =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.sech _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2]
    case csch =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.csch _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2]
    case coth =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.coth _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case arctanh =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.arctanh _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    case arcsinh =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (C.arcsinh _ h.2).comp t (ih h.1) using 1
      · rfl
      · simp only [derivativeExpr, eval, h2, Int.cast_one]
    all_goals exact (by simp [IsDifferentiable] at h)
  | app2 o a b iha ihb =>
    intro h
    cases o
    case add => exact (iha h.1).add (ihb h.2)
    case sub => exact (iha h.1).sub (ihb h.2)
    case mul => exact (iha h.1).mul (ihb h.2)
    case div =>
      have h2 : I.toInt? (((2 : ℤ)) : 𝕜) = some 2 := FieldInterpretation.toInt?_cast I 2
      convert (iha h.1).div (ihb h.2.1) h.2.2 using 1
      · rfl
      · simp only [derivativeExpr, eval]
        simp only [h2, zpow_ofNat]
    case root =>
      obtain ⟨ha, hx, h2, hr⟩ := h
      have hn : ∀ v, eval I (Function.update env x v) b = eval I (Function.update env x t) b :=
        fun v => eval_update_free env hx v t
      convert (C.root _ _ hr h2).comp t (iha ha) using 1
      · funext v
        simp only [eval, Function.comp_apply, hn v]
      · simp only [derivativeExpr, eval]
        push_cast
        ring
  | nil => intro h; simp [IsDifferentiable] at h
  | cons _ _ _ _ => intro h; simp [IsDifferentiable] at h
  | head _ _ _ => intro h; simp [IsDifferentiable] at h
  | fn _ _ _ => intro h; simp [IsDifferentiable] at h
  | bind _ _ _ _ _ _ => intro h; simp [IsDifferentiable] at h
  | pow a e iha ihe =>
    intro h
    obtain ⟨ha, hx, m, hm, h0⟩ := h
    have he : ∀ v, eval I (Function.update env x v) e = eval I (Function.update env x t) e :=
      fun v => eval_update_free env hx v t
    have hE : eval I (Function.update env x t) e = (m : 𝕜) := (I.toInt?_eq _ _).1 hm
    have hm1 : I.toInt? (eval I (Function.update env x t) e + ((-1 : ℤ) : 𝕜)) = some (m - 1) :=
      (I.toInt?_eq _ _).2 (by rw [hE]; push_cast; ring)
    convert (hasStrictDerivAt_zpow m _ h0).comp t (iha ha) using 1
    · funext v
      simp only [eval, Function.comp_apply, he v, hm]
    · simp only [derivativeExpr, eval]
      rw [hm1, hE]

/-- Where `IsDifferentiable` holds, definedness is an open condition: an expression defined at the point is
defined near it. -/
theorem eventually_defined (C : DerivativeLaws I) (x : String) (env : String → 𝕜) (t : 𝕜) :
    ∀ e : Expr, IsDifferentiable C x (Function.update env x t) e → Defined I (Function.update env x t) e →
      ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) e := by
  intro e
  induction e with
  | var n => intro _ _; exact Filter.Eventually.of_forall fun _ => trivial
  | int z => intro _ _; exact Filter.Eventually.of_forall fun _ => trivial
  | const c => intro _ _; exact Filter.Eventually.of_forall fun _ => trivial
  | app1 o a ih =>
    intro h hd
    cases o
    case neg => exact ih h hd
    case sin => exact ih h hd
    case cos => exact ih h hd
    case exp => exact ih h hd
    case ln =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.lnOpen _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case tan =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.tanOpen _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case arctan =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.arctanOpen _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case sinh =>
      filter_upwards [ih h hd.1] with v h1
      exact ⟨h1, C.sinhDef _⟩
    case cosh =>
      filter_upwards [ih h hd.1] with v h1
      exact ⟨h1, C.coshDef _⟩
    case arcsin =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.asinOpen _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case arccos =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.acosOpen _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case sec =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case csc =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case cot =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case tanh =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case sech =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case csch =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case coth =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case arctanh =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    case arcsinh =>
      have hc := (hasStrictDerivAt_eval C x env t a h.1).hasDerivAt.continuousAt
      filter_upwards [ih h.1 hd.1, hc.eventually (C.fnOpen _ _ h.2)] with v h1 h2
      exact ⟨h1, h2⟩
    all_goals exact (by simp [IsDifferentiable] at h)
  | app2 o a b iha ihb =>
    intro h hd
    cases o
    case add =>
      filter_upwards [iha h.1 hd.1, ihb h.2 hd.2] with v h1 h2
      exact ⟨h1, h2⟩
    case sub =>
      filter_upwards [iha h.1 hd.1, ihb h.2 hd.2] with v h1 h2
      exact ⟨h1, h2⟩
    case mul =>
      filter_upwards [iha h.1 hd.1, ihb h.2 hd.2] with v h1 h2
      exact ⟨h1, h2⟩
    case div =>
      have hc := (hasStrictDerivAt_eval C x env t b h.2.1).hasDerivAt.continuousAt
      filter_upwards [iha h.1 hd.1, ihb h.2.1 hd.2.1, hc.eventually_ne h.2.2] with v h1 h2 h3
      exact ⟨h1, h2, h3⟩
    case root =>
      obtain ⟨ha, hx, h2, hr⟩ := h
      have hn : ∀ v, eval I (Function.update env x v) b = eval I (Function.update env x t) b :=
        fun v => eval_update_free env hx v t
      have hnd : ∀ v, Defined I (Function.update env x v) b ↔ Defined I (Function.update env x t) b :=
        fun v => Calculus.defined_congr I b fun n hn' => by
          have : n ≠ x := fun h' => hx (h' ▸ hn')
          simp [Function.update, this]
      have hc := (hasStrictDerivAt_eval C x env t a ha).hasDerivAt.continuousAt
      filter_upwards [iha ha hd.1, hc.eventually (C.rootOpen _ _ hr h2)] with v h1 h3
      exact ⟨h1, (hnd v).2 hd.2.1, by rw [hn v]; exact h3⟩
  | nil => intro h _; simp [IsDifferentiable] at h
  | cons _ _ _ _ => intro h _; simp [IsDifferentiable] at h
  | head _ _ _ => intro h _; simp [IsDifferentiable] at h
  | fn _ _ _ => intro h _; simp [IsDifferentiable] at h
  | bind _ _ _ _ _ _ => intro h _; simp [IsDifferentiable] at h
  | pow a e iha ihe =>
    intro h hd
    obtain ⟨ha, hx, m, hm, h0⟩ := h
    have he : ∀ v, eval I (Function.update env x v) e = eval I (Function.update env x t) e :=
      fun v => eval_update_free env hx v t
    have hed : ∀ v, Defined I (Function.update env x v) e ↔ Defined I (Function.update env x t) e :=
      fun v => Calculus.defined_congr I e fun n hn' => by
        have : n ≠ x := fun h' => hx (h' ▸ hn')
        simp [Function.update, this]
    obtain ⟨hda, hde, m', hm', hne⟩ := hd
    have hmm : m' = m := by rw [hm] at hm'; exact (Option.some.inj hm').symm
    subst hmm
    have hc := (hasStrictDerivAt_eval C x env t a ha).hasDerivAt.continuousAt
    by_cases hneg : m' < 0
    · filter_upwards [iha ha hda, hc.eventually_ne (hne hneg)] with v h1 h3
      exact ⟨h1, (hed v).2 hde, m', by rw [he v]; exact hm, fun _ => h3⟩
    · filter_upwards [iha ha hda] with v h1
      exact ⟨h1, (hed v).2 hde, m', by rw [he v]; exact hm, fun h' => absurd h' hneg⟩

end OSR.SymbolicDerivative

module

public import OSR.HeadSemantics
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ElementaryDerivatives

@[expose] public section

/-! # A nonconstant affine branch argument

The complex slit pulls back to a thin set. In the real chart, write the argument as `y`;
a second affine base is then positive somewhere on `y > 0` exactly when its slope or its
intercept is positive. At an integral power it is enough for that base to be nonzero.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The written affine function in its bound variable, with constant terms `a` and `b`. -/
def affineBranchArgument (x a b : String) : Expr := .app2 .add (.var a) (.app2 .mul (.var b) (.var x))

/-- A cut of a nonconstant affine expression removes no complex open set. -/
theorem branchCutsAreThin_affine_argument {E : HeadInterpretation ℂ} {x a b : String} {cs : List Condition} {F : Expr}
    (ha : a ≠ x) (hb : b ≠ x) (h : .ne (.var b) (.int 0) ∈ cs) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F
      [affineBranchArgument x a b] := by
  apply branchCutsAreThin_of_hasNonzeroDerivativeNear
  intro env hc t _ e he
  obtain rfl := List.mem_singleton.1 he
  have hn := ne_zero_of_conditionHoldsWithPowers hc b h
  exact ⟨.of_forall fun _ => by simp [affineBranchArgument, DefinedWithPowers],
    ⟨fun _ => env b, .of_forall fun v => by
      simpa [affineBranchArgument, evalWithPowers, Function.update_of_ne ha, Function.update_of_ne hb] using
        And.intro (hasDerivAt_const_add_const_mul (a := env a) (b := env b) (t := v)) hn⟩⟩

/-- A real affine function which is positive at a point is positive on a neighborhood. -/
theorem eventually_affine_pos {a b x : ℝ} (h : 0 < a + b * x) : ∀ᶠ v in 𝓝 x, 0 < a + b * v :=
  (continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually (lt_mem_nhds h)

/-- The affine argument at the preimage of its chart coordinate. -/
theorem affine_argument_at_preimage {a b y : ℝ} (hb : b ≠ 0) :
    a + b * ((y - a) / b) = y := by
  field_simp
  ring

/-- A second affine function in the chart coordinate of `a + b*x`. -/
theorem affine_weight_in_chart (a b c d y : ℝ) :
    c + d * ((y - a) / b) = c - a * d / b + (d / b) * y := by
  ring

/-- A real affine function with nonzero slope has a positive value. -/
theorem affine_has_positive_value {a b : ℝ} (hb : b ≠ 0) : ∃ x : ℝ, 0 < a + b * x := by
  refine ⟨(1 - a) / b, ?_⟩
  field_simp
  nlinarith

/-- A nonconstant affine function cannot vanish throughout the positive ray. -/
private theorem affine_ne_zero_on_positive_ray {B D : ℝ} (hD : D ≠ 0) :
    ∃ y : ℝ, 0 < y ∧ B + D * y ≠ 0 := by
  by_cases h : B + D = 0
  · refine ⟨2, by norm_num, ?_⟩
    intro hn
    apply hD
    linarith
  · exact ⟨1, by norm_num, by simpa using h⟩

private theorem affine_positive_at_some_positive {C S : ℝ} (h : 0 < S ∨ 0 < C) :
    ∃ y : ℝ, 0 < y ∧ 0 < C + S * y := by
  rcases h with hs | hc
  · refine ⟨max 0 (-C / S) + 1, by positivity, ?_⟩
    have h1 : -C / S < max 0 (-C / S) + 1 := by linarith [le_max_right 0 (-C / S)]
    have h2 := (div_lt_iff₀ hs).1 h1
    linarith
  · have hh : ∀ᶠ y : ℝ in 𝓝 0, 0 < C + S * y :=
      eventually_affine_pos (show 0 < C + S * 0 by simpa using hc)
    have hh' := hh.filter_mono (show 𝓝[Set.Ioi (0 : ℝ)] 0 ≤ 𝓝 0 from nhdsWithin_le_nhds)
    have : NeBot (𝓝[Set.Ioi (0 : ℝ)] 0) := nhdsGT_neBot 0
    exact (hh'.and self_mem_nhdsWithin).exists.imp fun _ h => ⟨h.2, h.1⟩

/-- The weighted source and the positive target chart have a common point exactly in these cases. -/
theorem real_power_on_positive_ray (E : HeadInterpretation ℝ) {C S m : ℝ} (hS : S ≠ 0) :
    (∃ y : ℝ, 0 < y ∧ (PowerExtension.realWithHeads E).powDefined (C + S * y) m) ↔
      ((∃ k : ℤ, m = k) ∨ 0 < S) ∨ 0 < C := by
  constructor
  · rintro ⟨y, hy, hp⟩
    rcases hp with hp | ⟨_, hm⟩
    · by_contra! h
      linarith [mul_nonpos_of_nonpos_of_nonneg h.1.2 hy.le]
    · exact Or.inl (Or.inl hm)
  · rintro ((hm | hs) | hc)
    · obtain ⟨y, hy, hne⟩ := affine_ne_zero_on_positive_ray (B := C) hS
      exact ⟨y, hy, Or.inr ⟨hne, hm⟩⟩
    · obtain ⟨y, hy, hp⟩ := affine_positive_at_some_positive (C := C) (Or.inl hs)
      exact ⟨y, hy, Or.inl hp⟩
    · obtain ⟨y, hy, hp⟩ := affine_positive_at_some_positive (S := S) (Or.inr hc)
      exact ⟨y, hy, Or.inl hp⟩

end OSR.Toolkit

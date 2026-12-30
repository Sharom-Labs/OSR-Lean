module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.RealPoleCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public noncomputable section

/-! # Real rational terminals with real quadratic roots -/

namespace OSR.RubiExtension.Logarithms

private theorem real_opposite_roots {f g x : ℝ} (hfg : 0 < -f/g) (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0) :
    ∃ r : ℝ, r ≠ 0 ∧ x ≠ r ∧ x ≠ -r ∧ f = g*r*(-r) := by
  let r := Real.sqrt (-f/g)
  have hr2 : r^2 = -f/g := Real.sq_sqrt hfg.le
  have hr : r ≠ 0 := by
    intro h
    exact hfg.ne' (by simpa [h] using hr2.symm)
  have he : f = g*r*(-r) := by
    calc
      _ = -g*(-f/g) := by field_simp
      _ = _ := by rw [← hr2]; ring
  have eq (y : ℝ) : quadratic f g y = g*(y-r)*(y+r) := by
    unfold quadratic; rw [he]; ring
  exact ⟨r,hr,fun h => hQ (by simp [eq,h]),fun h => hQ (by simp [eq,h]),he⟩

/-- The two roots of a nondegenerate quadratic supply the logarithmic
letters. The bare pole `q` need not be one of those roots. -/
theorem real_quadratic_log_pole_covers {L : ℝ → ℝ} {f g β x q : ℝ}
    (hfg : 0 < -f/g) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0) (hx : x ≠ q)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (L x/(x-q)) x := by
  obtain ⟨r, _, hpos, hneg, he⟩ := real_opposite_roots hfg hg hQ
  let R : Bool → ℝ := fun b => if b then r else -r
  have hroot : ∀ j ∈ (Finset.univ : Finset Bool), id x ≠ R j := by
    intro j _
    cases j <;> simp [R, hpos, hneg]
  refine (real_finite_letters_cover Finset.univ (fun _ : Bool => β) R
    (T := id) (L := L) (a := q) (hasDerivAt_id x) hx hroot ?_).imp ?_
  · apply hL.congr_deriv
    rw [quadratic_log_slope_at_roots hg he (add_neg_cancel r) hpos hneg, Fintype.univ_bool, Finset.sum_pair (by decide)]
    simp only [R, Bool.false_eq_true, ite_false, ite_true, id_eq, mul_one_div]
  · intro U hU
    exact hU.congr_deriv (by simp; ring)

private theorem real_quadratic_inv_partial_fractions {f g r x : ℝ}
    (hg : g ≠ 0) (hr : r ≠ 0) (hp : x ≠ r) (hm : x ≠ -r)
    (he : f = g*r*(-r)) :
    (quadratic f g x)⁻¹ = (1/(x-r)-1/(x-(-r)))/(2*g*r) := by
  rw [show quadratic f g x = g*(x-r)*(x-(-r)) by unfold quadratic; rw [he]; ring]
  field_simp [sub_ne_zero.mpr hp, sub_ne_zero.mpr hm]
  ring

/-- The quadratic reciprocal, with or without the log factor, uses two
simple poles. The proof does not divide by the running variable. -/
theorem real_quadratic_log_reciprocal_covers {L : ℝ → ℝ} {f g β x : ℝ}
    (hfg : 0 < -f/g) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (L x/quadratic f g x) x := by
  obtain ⟨r, hr, hpos, hneg, he⟩ := real_opposite_roots hfg hg hQ
  obtain ⟨Vp, dp⟩ := real_quadratic_log_pole_covers hfg hg hQ hpos hL
  obtain ⟨Vm, dm⟩ := real_quadratic_log_pole_covers hfg hg hQ hneg hL
  refine ⟨_, ((dp.sub dm).div_const (2*g*r)).congr_deriv ?_⟩
  have hp := real_quadratic_inv_partial_fractions hg hr hpos hneg he
  rw [div_eq_mul_inv (L x) (quadratic f g x), hp]
  ring

/-- The `x/Q` pole exponent has a quadratic primitive in the written log
when the log varies. At zero slope, use a locally fixed logarithmic
chart for the bare `x/Q` weight instead of dividing by the slope. -/
theorem real_quadratic_log_first_pole_covers {L : ℝ → ℝ} {f g β x : ℝ}
    (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (x*L x/quadratic f g x) x := by
  by_cases hβ : β = 0
  · have hq : HasDerivAt (quadratic f g) (2*g*x) x := by
      change HasDerivAt (fun t => f+g*t^2) _ x
      exact ((((hasDerivAt_id' x).pow 2).const_mul g).const_add f).congr_deriv (by ring)
    have h := (Real.hasDerivAt_log hQ).comp x hq
    refine ⟨_, (h.const_mul (L x/(2*g))).congr_deriv ?_⟩
    field_simp
  · refine ⟨_, ((hL.pow 2).div_const (4*β*g)).congr_deriv ?_⟩
    field_simp
    ring

/-- At the origin pole the two quadratic letters coalesce into one real
letter in the square coordinate. The resulting primitive is a function
of the original variable and does not need real quadratic roots. -/
theorem real_quadratic_log_origin_pole_covers {L : ℝ → ℝ} {f g β x : ℝ}
    (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0) (hx : x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (L x/x) x := by
  have dT : HasDerivAt (fun t : ℝ => t^2) (2*x) x := by
    exact ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
  have hne : x^2 ≠ -f/g := by
    intro he
    apply hQ
    unfold quadratic
    rw [he]
    field_simp
    ring
  have dL : HasDerivAt L (∑ j ∈ ({()} : Finset Unit), β*(2*x/(x^2-(-f/g)))) x := by
    apply hL.congr_deriv
    simp only [Finset.sum_singleton]
    have he : x^2-(-f/g) = quadratic f g x/g := by unfold quadratic; field_simp; ring
    rw [he]
    field_simp
  obtain ⟨F, dF⟩ := real_finite_letters_cover ({()} : Finset Unit) (fun _ => β)
    (fun _ => -f/g) (a := 0) dT (pow_ne_zero 2 hx) (fun _ _ => hne) dL
  refine ⟨_, (dF.div_const 2).congr_deriv ?_⟩
  change (L x * (2*x/(x^2-0)))/2 = _
  rw [sub_zero]
  field_simp

/-- The bare reciprocal needs no real-root assumption: the conjugate
case is the released quadratic `ArcTan` primitive. -/
theorem real_quadratic_bare_reciprocal_covers {f g x : ℝ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0) : ∃ U, HasDerivAt U (1/quadratic f g x) x := by
  by_cases hh : 0 < -f/g
  · have h : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (2*0*g*x/quadratic f g x) x := by
      simpa using hasDerivAt_const x (1 : ℝ)
    exact real_quadratic_log_reciprocal_covers hh hg hQ h
  · have h : 0 < g/f := by
      rcases (div_ne_zero hf hg).lt_or_gt with hn | hp
      · exact False.elim (hh (by rw [neg_div]; exact neg_pos.2 hn))
      · rw [← inv_div]; positivity
    let v := Real.sqrt (g/f)
    have hv : v ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have hvv : v^2 = g/f := Real.sq_sqrt h.le
    have he : 1+(v*x)^2 = quadratic f g x/f := by
      rw [mul_pow,hvv]; unfold quadratic; field_simp
    have d := (((Real.hasDerivAt_arctan (v*x)).comp x ((hasDerivAt_id' x).const_mul v)).div_const (f*v))
    refine ⟨_, d.congr_deriv ?_⟩
    simp only [mul_one]
    rw [he]
    field_simp

/-- At all coefficient signs the even zero order and the three odd
terminal weights have real primitives. Only the logarithm over `Q`
without a monomial factor is not asserted here. -/
theorem real_quadratic_integer_partial_bases {L : ℝ → ℝ} {f g β x : ℝ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    (∃ U, HasDerivAt U (L x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/(x*quadratic f g x)) x) ∧
    (∃ U, HasDerivAt U (x*L x/quadratic f g x) x) := by
  have hp (hx : x ≠ 0) := real_quadratic_log_origin_pole_covers hg hQ hx hL
  have hfirst := real_quadratic_log_first_pole_covers hg hQ hL
  refine ⟨?_, hp, ?_, hfirst⟩
  · obtain ⟨V, dV⟩ := real_quadratic_bare_reciprocal_covers hf hg hQ
    refine ⟨_, ((((hasDerivAt_id' x).mul hL).sub ((hasDerivAt_id' x).const_mul (2*β))).add
      (dV.const_mul (2*β*f))).congr_deriv ?_⟩
    field_simp
    unfold quadratic
    ring
  · intro hx
    obtain ⟨U, dU⟩ := hp hx
    obtain ⟨V, dV⟩ := hfirst
    refine ⟨_, ((dU.sub (dV.const_mul g)).div_const f).congr_deriv ?_⟩
    field_simp
    unfold quadratic
    ring

/-- Four rational base orders from Q1/Q2. The primitive stays in `x` and
keeps the original logarithm. Both root letters and the pole
primitives have independent real interpretations. -/
theorem real_quadratic_integer_bases {L : ℝ → ℝ} {f g β x : ℝ}
    (hfg : 0 < -f/g) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    (∃ U, HasDerivAt U (L x) x) ∧
    (∃ U, HasDerivAt U (L x/quadratic f g x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/(x*quadratic f g x)) x) := by
  have hf : f ≠ 0 := by intro e; simp [e] at hfg
  have hrec := real_quadratic_log_reciprocal_covers hfg hg hQ hL
  obtain ⟨h₀,h₁,h₂,_⟩ := real_quadratic_integer_partial_bases hf hg hQ hL
  exact ⟨h₀,hrec,h₁,h₂⟩

end OSR.RubiExtension.Logarithms

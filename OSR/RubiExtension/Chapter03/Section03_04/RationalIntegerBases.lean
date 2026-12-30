module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.ComplexPoleCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure
import OSR.Toolkit.ComplexSquareRoots

@[expose] public noncomputable section

/-! # Rational terminals for integer orders of the aligned quadratic -/

namespace OSR.RubiExtension.Logarithms

private theorem opposite_roots {f g x : ℂ} (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ x ≠ r ∧ x ≠ -r ∧ f = g*r*(-r) := by
  let r := ComplexFunctions.sqrt (-f/g)
  have hr2 : r^2 = -f/g := Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  have hr : r ≠ 0 := by
    intro h
    exact (div_ne_zero (neg_ne_zero.mpr hf) hg) (by simpa [h] using hr2.symm)
  have he : f = g*r*(-r) := by
    calc
      _ = -g*(-f/g) := by field_simp
      _ = _ := by rw [← hr2]; ring
  have eq (y : ℂ) : quadratic f g y = g*(y-r)*(y+r) := by
    unfold quadratic; rw [he]; ring
  exact ⟨r,hr,fun h => hQ (by simp [eq,h]),fun h => hQ (by simp [eq,h]),he⟩

/-- The two roots of a nondegenerate quadratic supply the logarithmic
letters. The bare pole `q` need not be one of those roots. -/
theorem complex_quadratic_log_pole_covers {L : ℂ → ℂ} {f g β x q : ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0) (hx : x ≠ q)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (L x/(x-q)) x := by
  obtain ⟨r, _, hpos, hneg, he⟩ := opposite_roots hf hg hQ
  let R : Bool → ℂ := fun b => if b then r else -r
  have hroot : ∀ j ∈ (Finset.univ : Finset Bool), id x ≠ R j := by
    intro j _
    cases j <;> simp [R, hpos, hneg]
  refine (complex_finite_letters_cover Finset.univ (fun _ : Bool => β) R
    (T := id) (L := L) (a := q) (hasDerivAt_id x) hx hroot ?_).imp ?_
  · apply hL.congr_deriv
    rw [quadratic_log_slope_at_roots hg he (add_neg_cancel r) hpos hneg, Fintype.univ_bool, Finset.sum_pair (by decide)]
    simp only [R, Bool.false_eq_true, ite_false, ite_true, id_eq, mul_one_div]
  · intro U hU
    exact hU.congr_deriv (by simp; ring)

private theorem quadratic_inv_partial_fractions {f g r x : ℂ}
    (hg : g ≠ 0) (hr : r ≠ 0) (hp : x ≠ r) (hm : x ≠ -r)
    (he : f = g*r*(-r)) :
    (quadratic f g x)⁻¹ = (1/(x-r)-1/(x-(-r)))/(2*g*r) := by
  rw [show quadratic f g x = g*(x-r)*(x-(-r)) by unfold quadratic; rw [he]; ring]
  field_simp [sub_ne_zero.mpr hp, sub_ne_zero.mpr hm]
  ring

/-- The quadratic reciprocal, with or without the log factor, uses two
simple poles. The proof does not divide by the running variable. -/
theorem complex_quadratic_log_reciprocal_covers {L : ℂ → ℂ} {f g β x : ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (L x/quadratic f g x) x := by
  obtain ⟨r, hr, hpos, hneg, he⟩ := opposite_roots hf hg hQ
  obtain ⟨Vp, dp⟩ := complex_quadratic_log_pole_covers hf hg hQ hpos hL
  obtain ⟨Vm, dm⟩ := complex_quadratic_log_pole_covers hf hg hQ hneg hL
  refine ⟨_, ((dp.sub dm).div_const (2*g*r)).congr_deriv ?_⟩
  have hp := quadratic_inv_partial_fractions hg hr hpos hneg he
  rw [div_eq_mul_inv (L x) (quadratic f g x), hp]
  ring

/-- The `x/Q` pole exponent has a quadratic primitive in the written log
when the log varies. At zero slope, use a locally fixed logarithmic
chart for the bare `x/Q` weight instead of dividing by the slope. -/
theorem complex_quadratic_log_first_pole_covers {L : ℂ → ℂ} {f g β x : ℂ}
    (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    ∃ U, HasDerivAt U (x*L x/quadratic f g x) x := by
  by_cases hβ : β = 0
  · have hq : HasDerivAt (quadratic f g) (2*g*x) x := by
      change HasDerivAt (fun t => f+g*t^2) _ x
      exact ((((hasDerivAt_id' x).pow 2).const_mul g).const_add f).congr_deriv (by ring)
    have h := complex_pole_log_chart (a := 0) hq (by simpa only [sub_zero] using hQ)
    rw [sub_zero] at h
    refine ⟨_, (h.const_mul (L x/(2*g))).congr_deriv ?_⟩
    field_simp
  · refine ⟨_, ((hL.pow 2).div_const (4*β*g)).congr_deriv ?_⟩
    field_simp
    ring

/-- Four rational base orders from Q1/Q2. The primitive stays in `x` and
keeps the original logarithm; the complex logarithms used for simple
poles are normalized only at the fixed reference point. -/
theorem complex_quadratic_integer_bases {L : ℂ → ℂ} {f g β x : ℂ}
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) :
    (∃ U, HasDerivAt U (L x) x) ∧
    (∃ U, HasDerivAt U (L x/quadratic f g x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/(x*quadratic f g x)) x) := by
  have hrec := complex_quadratic_log_reciprocal_covers hf hg hQ hL
  have hpole (hx : x ≠ 0) : ∃ U, HasDerivAt U (L x/x) x := by
    simpa only [sub_zero] using complex_quadratic_log_pole_covers hf hg hQ hx hL
  refine ⟨?_, hrec, hpole, ?_⟩
  · have h : HasDerivAt (fun _ : ℂ => (1 : ℂ)) (2*0*g*x/quadratic f g x) x := by
      simpa using hasDerivAt_const x (1 : ℂ)
    obtain ⟨V, dV⟩ := complex_quadratic_log_reciprocal_covers hf hg hQ h
    refine ⟨_, ((((hasDerivAt_id' x).mul hL).sub ((hasDerivAt_id' x).const_mul (2*β))).add
      (dV.const_mul (2*β*f))).congr_deriv ?_⟩
    field_simp
    unfold quadratic
    ring
  · intro hx
    obtain ⟨U, dU⟩ := hpole hx
    obtain ⟨V, dV⟩ := complex_quadratic_log_first_pole_covers hg hQ hL
    refine ⟨_, ((dU.sub (dV.const_mul g)).div_const f).congr_deriv ?_⟩
    field_simp
    unfold quadratic
    ring

end OSR.RubiExtension.Logarithms

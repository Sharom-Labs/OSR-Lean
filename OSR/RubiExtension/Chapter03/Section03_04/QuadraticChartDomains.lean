module

public import OSR.Heads.PolyLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Choosing the local quadratic charts

The signs selected here are constants at a reference point. They are not taken anew
as the point varies in a derivative. -/

namespace OSR.RubiExtension.Logarithms

theorem slit_or_neg {z : ℂ} (h : z ≠ 0) :
    z ∈ Complex.slitPlane ∨ -z ∈ Complex.slitPlane := by
  rcases eq_or_ne z.im 0 with hi | hi
  · have hr : z.re ≠ 0 := by intro e; exact h (Complex.ext (by simpa using e) (by simpa using hi))
    rcases lt_or_gt_of_ne hr with hn | hp
    · exact .inr (.inl (by simpa using neg_pos.2 hn))
    · exact .inl (.inl hp)
  · exact .inl (.inr hi)

/-- For the direct and reciprocal dilogarithms at a finite point different from 1,
one chart always exists. -/
theorem polyLogPlane_or_inv {z : ℂ} (h : z ≠ 1) :
    z ∈ Heads.polyLogPlane ∨ (z⁻¹ ∈ Heads.polyLogPlane ∧ z ∈ Complex.slitPlane) := by
  by_cases hz : z ∈ Heads.polyLogPlane
  · exact .inl hz
  · have hzr : ¬ z.re < 1 := fun e => hz (.inr e)
    have hi : z.im = 0 := of_not_not (fun e => hz (.inl e))
    have e : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have hh : 1 < z.re := lt_of_le_of_ne (le_of_not_gt hzr)
      (fun k => h (by rw [e, ← k]; norm_num))
    refine .inr ⟨.inr ?_, .inl (zero_lt_one.trans hh)⟩
    · rw [e, ← Complex.ofReal_inv, Complex.ofReal_re]
      exact inv_lt_one_of_one_lt₀ hh

/-- Select an inverse hyperbolic tangent chart whenever `y` is nonzero and not an endpoint. -/
theorem arctanh_chart_exists {y : ℂ} (h0 : y ≠ 0) (hp : y ≠ 1) (hm : y ≠ -1) :
    ∃ recip : Bool, FieldInterpretation.complex.fnDefined .arctanh (if recip then y⁻¹ else y) := by
  rcases eq_or_ne y.im 0 with hi | hi
  · have e : y = (y.re : ℂ) := Complex.ext (by simp) (by simpa using hi)
    have hn : y.re ≠ 0 := fun h => h0 (by rw [e,h]; norm_num)
    have hp' : y.re ≠ 1 := fun h => hp (by rw [e,h]; norm_num)
    have hm' : y.re ≠ -1 := fun h => hm (by rw [e,h]; norm_num)
    have strip (u : ℝ) (lo : -1 < u) (up : u < 1) :
        FieldInterpretation.complex.fnDefined .arctanh (u : ℂ) := by
      refine ⟨.inl ?_, .inl ?_⟩ <;> simp <;> linarith
    by_cases hb : -1 < y.re ∧ y.re < 1
    · exact ⟨false, by change FieldInterpretation.complex.fnDefined .arctanh y; rw [e]; exact strip _ hb.1 hb.2⟩
    · have hb' : y.re < -1 ∨ 1 < y.re := by
        by_contra! hf
        exact hb ⟨lt_of_le_of_ne hf.1 hm'.symm, lt_of_le_of_ne hf.2 hp'⟩
      have hB : -1 < y.re⁻¹ ∧ y.re⁻¹ < 1 := by
        rcases hb' with hl | hr
        · have hh : 1 < -y.re := by linarith
          have h := inv_lt_one_of_one_lt₀ hh
          rw [inv_neg] at h
          exact ⟨by linarith, lt_of_lt_of_le (inv_lt_zero.2 (hl.trans (by norm_num))) zero_le_one⟩
        · exact ⟨by linarith [inv_pos.2 (zero_lt_one.trans hr)], inv_lt_one_of_one_lt₀ hr⟩
      exact ⟨true, by change FieldInterpretation.complex.fnDefined .arctanh y⁻¹; rw [e, ← Complex.ofReal_inv]; exact strip _ hB.1 hB.2⟩
  · exact ⟨false, ⟨.inr (by simpa using hi), .inr (by simpa using hi)⟩⟩

/-- For nonzero `s²=f+g*x²` and nonzero constant roots `r²=f`, `v²=g`, the
signs of `v` and then `r` can put the two arguments of the Q4 even base off their cuts. -/
theorem euler_chart_signs {s r v x : ℂ} (hs : s ≠ 0) (hr : r ≠ 0)
    (h : s^2 = r^2+v^2*x^2) :
    ∃ R V : ℂ, R^2 = r^2 ∧ V^2 = v^2 ∧
      (s+V*x)/R ∈ Complex.slitPlane ∧ -((s-V*x)/R)^2 ∈ Heads.polyLogPlane := by
  have chooseR (V : ℂ) (hV : V^2 = v^2)
      (hT : (s+V*x)/r ≠ 0) (hZ : -((s-V*x)/r)^2 ∈ Heads.polyLogPlane) :
      ∃ R V : ℂ, R^2 = r^2 ∧ V^2 = v^2 ∧
        (s+V*x)/R ∈ Complex.slitPlane ∧ -((s-V*x)/R)^2 ∈ Heads.polyLogPlane := by
    rcases slit_or_neg hT with ht | ht
    · exact ⟨r,V,rfl,hV,ht,hZ⟩
    · exact ⟨-r,V,neg_sq _,hV,by rwa [div_neg],by rwa [div_neg, neg_sq]⟩
  let T := (s+v*x)/r
  let U := (s-v*x)/r
  have hu : T*U = 1 := by dsimp [T,U]; field_simp; linear_combination h
  have ht0 : T ≠ 0 := by intro hh; simp [hh] at hu
  have hu0 : U ≠ 0 := by intro hh; simp [hh] at hu
  have hzero : -(U^2) ≠ 1 := by
    intro he
    have hh : T+U = 0 := by linear_combination -T*he - U*hu
    apply hs
    apply (mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num) ?_ : s = 0)
    rw [mul_zero]
    dsimp [T,U] at hh
    field_simp at hh
    linear_combination hh
  rcases polyLogPlane_or_inv hzero with hh | hh
  · exact chooseR v rfl ht0 hh
  · have hi : (-(U^2))⁻¹ = -(T^2) := by
      field_simp [hu0]
      linear_combination (T*U+1)*hu
    have hz := hh.1
    rw [hi] at hz
    exact chooseR (-v) (neg_sq _) (by simpa [T,U, sub_eq_add_neg] using hu0)
      (by simpa [T] using hz)

end OSR.RubiExtension.Logarithms

namespace OSR.RubiExtension.Logarithms

/-- Number of steps of size one outside the terminal monomial band. A Q1 step
of size two can skip one unit of distance, but cannot keep the same distance. -/
def monomialDistance (m : ℤ) : ℕ := (m-1).toNat + (-1-m).toNat

/-- For the half-integer exponent `r = k-1/2`, `k=0` is the square-root base. -/
def radicalDistance (k : ℤ) : ℕ := k.natAbs

/-- A lattice point is terminal for the monomial reduction, or its prescribed
step makes the monomial distance strictly smaller. -/
theorem monomial_dispatch (m : ℤ) :
    (1 < m ∧ monomialDistance (m-2) < monomialDistance m) ∨
    (m < -1 ∧ monomialDistance (m+2) < monomialDistance m) ∨
    m = -1 ∨ m = 0 ∨ m = 1 := by
  unfold monomialDistance
  omega

/-- The second stage applies only after the monomial order has stopped moving. -/
theorem radical_dispatch (k : ℤ) :
    (0 < k ∧ radicalDistance (k-1) < radicalDistance k) ∨
    (k < 0 ∧ radicalDistance (k+1) < radicalDistance k) ∨ k = 0 := by
  unfold radicalDistance
  omega

/-- At the exponent of the work set, the Q1 lowering denominator has no
resonance; its nonconstant factor is the positive integer `m`. -/
theorem work_lower_denominator_ne_zero {K : Type} [Field K] [CharZero K]
    {g : K} (hg : g ≠ 0) {m : ℤ} (hm : 1 < m) :
    g*((m : K)+2*(-1/2)+1) ≠ 0 := by
  have e : (m : K)+2*(-1/2)+1 = m := by ring
  rw [e]
  exact mul_ne_zero hg (Int.cast_ne_zero.mpr (by omega))

/-- A second-stage raising step may also break the first-stage resonance in
place. The next first-stage step then decreases the monomial order. Writing
`k=2r`, the score reserves one extra unit for a resonant point. -/
def monomialScore (m k : ℤ) : ℕ :=
  2*monomialDistance m + if 1 < m ∧ m+k+1 = 0 then 1 else 0

theorem resonance_score_decreases {m k : ℤ} (hm : 1 < m) (hk : m+k+1 = 0) :
    monomialScore m (k+2) < monomialScore m k ∧ k+2 ≠ 0 := by
  have hn : ¬ (1 < m ∧ m+(k+2)+1 = 0) := by omega
  simp only [monomialScore, ite_eq_left (And.intro hm hk), ite_eq_right hn]
  omega

theorem lower_monomial_score_decreases {m k : ℤ} (hm : 1 < m) :
    monomialScore (m-2) k < monomialScore m k := by
  unfold monomialScore monomialDistance
  split <;> split <;> omega

end OSR.RubiExtension.Logarithms

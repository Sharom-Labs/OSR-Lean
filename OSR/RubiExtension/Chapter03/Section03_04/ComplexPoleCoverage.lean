module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure

@[expose] public noncomputable section

/-! # Local complex coverage for rational logarithmic kernels -/

namespace OSR.RubiExtension.Logarithms

private theorem one_sub_slit {z : ℂ} (h : z ∈ Heads.polyLogPlane) :
    1-z ∈ Complex.slitPlane := by
  rcases h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.2 h)

/-- The normalized pole logarithm uses a parameter fixed at the reference
point. Its argument is one there, even when the unnormalized pole is on a cut. -/
theorem complex_pole_log_chart {T : ℂ → ℂ} {x τ a : ℂ}
    (hT : HasDerivAt T τ x) (ha : T x ≠ a) :
    HasDerivAt (fun t => Complex.log ((T t-a)/(T x-a))) (τ/(T x-a)) x := by
  have hcut : (T x-a)/(T x-a) ∈ Complex.slitPlane := by
    rw [div_self (sub_ne_zero.2 ha)]; simp
  apply ((Complex.hasDerivAt_log hcut).comp x ((hT.sub_const a).div_const (T x-a))).congr_deriv
  rw [div_self (sub_ne_zero.2 ha), inv_one, one_mul]

/-- The bare pole needs only two alternatives, both in the source variable.
Neither the reference point nor its value has to appear in the primitive:
freeze the sign on any open subset where the corresponding log is regular. -/
theorem complex_pole_log_two_charts {T : ℂ → ℂ} {x τ a : ℂ}
    (hT : HasDerivAt T τ x) (ha : T x ≠ a) :
    (T x-a ∈ Complex.slitPlane ∧
      HasDerivAt (fun t => Complex.log (T t-a)) (τ/(T x-a)) x) ∨
    (-(T x-a) ∈ Complex.slitPlane ∧
      HasDerivAt (fun t => Complex.log (-(T t-a))) (τ/(T x-a)) x) := by
  rcases slit_or_neg (sub_ne_zero.2 ha) with h | h
  · refine .inl ⟨h, ?_⟩
    apply ((Complex.hasDerivAt_log h).comp x (hT.sub_const a)).congr_deriv
    rw [div_eq_inv_mul]
  · refine .inr ⟨h, ?_⟩
    apply ((Complex.hasDerivAt_log h).comp x (hT.sub_const a).neg).congr_deriv
    rw [inv_neg, neg_mul_neg, div_eq_inv_mul]

/-- The direct dilogarithm pair, useful when the two log letters are nonreal. -/
theorem complex_direct_letter {T : ℂ → ℂ} {x τ a r : ℂ}
    (hT : HasDerivAt T τ x) (hr : r ≠ a) (ha : T x ≠ a) :
    let Z := fun t => (T t-a)/(r-a)
    Z x ∈ Heads.polyLogPlane →
    HasDerivAt (fun t => Complex.log (1-Z t)) (τ/(T x-r)) x ∧
    HasDerivAt (fun t => -Heads.complexPolyLog 2 (Z t)) (Complex.log (1-Z x)*τ/(T x-a)) x := by
  dsimp only
  intro hz
  let Z := fun t => (T t-a)/(r-a)
  have dZ := (hT.sub_const a).div_const (r-a)
  have hcut := one_sub_slit hz
  have hb : T x ≠ r := by
    intro he
    have e : Z x = 1 := by dsimp [Z]; rw [he, div_self (sub_ne_zero.2 hr)]
    exact Complex.slitPlane_ne_zero hcut (by change 1-Z x = _; rw [e, sub_self])
  have hB : HasDerivAt (fun t => Complex.log (1-Z t)) (τ/(T x-r)) x := by
    apply ((Complex.hasDerivAt_log hcut).comp x (dZ.neg.const_add 1)).congr_deriv
    change (1-Z x)⁻¹ * -(τ/(r-a)) = _
    rw [show 1-Z x = -(T x-r)/(r-a) by dsimp [Z]; field_simp; ring]
    field_simp [sub_ne_zero.2 hb]
  have hG := distinct_pole_holds_complex (gamma := 0) hT hr ha (complex_pole_log_chart hT ha) hz
  exact ⟨hB, by simpa only [zero_mul, sub_zero] using hG⟩

/-- Either direct or reciprocal coordinates suffice for each distinct letter.
This does not require `Re[z] ≠ 1` as the single written square-root fold does. -/
theorem complex_distinct_letter_chart {T : ℂ → ℂ} {x τ a r : ℂ}
    (hT : HasDerivAt T τ x) (hr : r ≠ a) (ha : T x ≠ a) (hb : T x ≠ r) :
    ∃ recip : Bool,
      let Z := fun t => (T t-a)/(r-a)
      let B := fun t => if recip then Complex.log (1-(Z t)⁻¹)+Complex.log (Z t)
        else Complex.log (1-Z t)
      let G := fun t => if recip then Heads.complexPolyLog 2 ((Z t)⁻¹)+(Complex.log (Z t))^2/2
        else -Heads.complexPolyLog 2 (Z t)
      HasDerivAt B (τ/(T x-r)) x ∧ HasDerivAt G (B x*τ/(T x-a)) x := by
  let Z := fun t => (T t-a)/(r-a)
  have hneq : Z x ≠ 1 := by
    intro h; apply hb
    have he := (div_eq_iff (sub_ne_zero.2 hr)).1 h
    change (T x-a) = 1*(r-a) at he
    linear_combination he
  have hE := complex_pole_log_chart hT ha
  rcases polyLogPlane_or_inv hneq with hZ | ⟨hZI,hZ⟩
  · obtain ⟨hB,hG⟩ := complex_direct_letter hT hr ha hZ
    exact ⟨false, hB, hG⟩
  · have hB := reciprocal_log_slope hT hr ha hb
      (Complex.hasDerivAt_log (one_sub_slit hZI)) (Complex.hasDerivAt_log hZ)
    have hG := distinct_pole_reciprocal_holds_complex (gamma := 0) hT hr ha hE hZI hZ
    exact ⟨true, hB, by simpa only [ite_true, zero_mul, sub_zero] using hG⟩

/-- A complex rational simple-pole kernel against any finite sum of regular
logarithmic letters. Coincident letters use the square of the fixed-chart
logarithm. This existence theorem is independent of a Rubi chart selector. -/
theorem complex_finite_letters_cover {ι : Type} (letters : Finset ι)
    (β r : ι → ℂ) {T L : ℂ → ℂ} {x τ a : ℂ}
    (hT : HasDerivAt T τ x) (ha : T x ≠ a) (hr : ∀ j ∈ letters, T x ≠ r j)
    (hL : HasDerivAt L (∑ j ∈ letters, β j*(τ/(T x-r j))) x) :
    ∃ F : ℂ → ℂ, HasDerivAt F (L x*(τ/(T x-a))) x := by
  classical
  obtain ⟨negate, dE⟩ : ∃ negate : Bool,
      HasDerivAt (fun t => if negate then Complex.log (-(T t-a))
        else Complex.log (T t-a)) (τ/(T x-a)) x := by
    rcases complex_pole_log_two_charts hT ha with ⟨_, h⟩ | ⟨_, h⟩
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let E := fun t => if negate then Complex.log (-(T t-a)) else Complex.log (T t-a)
  have h (j : ι) (hj : j ∈ letters) : ∃ B G : ℂ → ℂ,
      HasDerivAt B (τ/(T x-r j)) x ∧ HasDerivAt G (B x*(τ/(T x-a))) x := by
    by_cases hja : r j = a
    · refine ⟨E, (fun t => (E t)^2/2), ?_, ?_⟩
      · simpa only [hja] using dE
      · apply ((dE.pow 2).div_const 2).congr_deriv
        simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring
    · obtain ⟨recip, hB,hG⟩ := complex_distinct_letter_chart hT hja ha (hr j hj)
      exact ⟨_,_,hB,hG.congr_deriv (by ring)⟩
  have h' (j : ι) : ∃ B G : ℂ → ℂ, j ∈ letters →
      HasDerivAt B (τ/(T x-r j)) x ∧ HasDerivAt G (B x*(τ/(T x-a))) x := by
    by_cases hj : j ∈ letters
    · obtain ⟨B,G,d⟩ := h j hj
      exact ⟨B,G,fun _ => d⟩
    · exact ⟨0,0,fun h => (hj h).elim⟩
  choose B G hBG using h'
  exact ⟨_, simple_pole_with_letters letters β B G E _ hL
    (fun j hj => (hBG j hj).1) (fun j hj => (hBG j hj).2) dE⟩

end OSR.RubiExtension.Logarithms

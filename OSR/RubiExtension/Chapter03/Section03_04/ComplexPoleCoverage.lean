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

/-- The guard of one dilogarithm chart, with the choice held fixed. -/
def complexLetterChartDomain (recip : Bool) : Set ℂ :=
  {z | z ≠ 0 ∧ if recip then z⁻¹ ∈ Heads.polyLogPlane ∧ z ∈ Complex.slitPlane
    else z ∈ Heads.polyLogPlane}

private theorem isOpen_polyLogPlane : IsOpen Heads.polyLogPlane := by
  change IsOpen ({z : ℂ | z.im ≠ 0} ∪ {z : ℂ | z.re < 1})
  exact (isOpen_ne_fun Complex.continuous_im continuous_const).union
    (isOpen_lt Complex.continuous_re continuous_const)

/-- The alternate letter rule is valid on a neighborhood, not just at the
isolated points where the other letter rule encounters its cut. -/
theorem isOpen_complexLetterChartDomain (recip : Bool) :
    IsOpen (complexLetterChartDomain recip) := by
  cases recip
  · exact (isOpen_ne_fun continuous_id continuous_const).inter isOpen_polyLogPlane
  · refine isOpen_iff_mem_nhds.mpr fun z ⟨hz, hInv, hLog⟩ => ?_
    have h₁ : ∀ᶠ w in nhds z, w ≠ 0 :=
      (isOpen_ne_fun continuous_id continuous_const).mem_nhds hz
    have h₂ := (continuousAt_inv₀ hz).eventually_mem (isOpen_polyLogPlane.mem_nhds hInv)
    have h₃ := Complex.isOpen_slitPlane.mem_nhds hLog
    filter_upwards [h₁, h₂, h₃] with w hw hi hl
    exact ⟨hw, hi, hl⟩

/-- The two fixed letter guards cover every regular normalized letter. -/
theorem complexLetterChartDomain_cover {z : ℂ} (h₀ : z ≠ 0) (h₁ : z ≠ 1) :
    ∃ recip, z ∈ complexLetterChartDomain recip := by
  rcases polyLogPlane_or_inv h₁ with h | h
  · exact ⟨false, h₀, h⟩
  · exact ⟨true, h₀, h⟩

/-- A choice at the reference point is still regular on an entire
neighborhood. The guard follows the branch, not the differentiating variable. -/
theorem complex_letter_chart_neighborhood {T : ℂ → ℂ} {x a r : ℂ}
    (hT : ContinuousAt T x) (hr : r ≠ a) (ha : T x ≠ a) (hb : T x ≠ r) :
    ∃ recip : Bool, ∀ᶠ t in nhds x, (T t-a)/(r-a) ∈ complexLetterChartDomain recip := by
  have hZ : ContinuousAt (fun t => (T t-a)/(r-a)) x := (hT.sub continuousAt_const).div_const _
  have hne : (T x-a)/(r-a) ≠ 1 := by
    intro h
    apply hb
    have he := (div_eq_iff (sub_ne_zero.2 hr)).1 h
    linear_combination he
  obtain ⟨recip, hchart⟩ := complexLetterChartDomain_cover
    (div_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hr)) hne
  exact ⟨recip, hZ.eventually_mem ((isOpen_complexLetterChartDomain recip).mem_nhds hchart)⟩

/-- Logarithmic correction for one distinct letter. -/
def complexLetterLog (recip : Bool) (z : ℂ) : ℂ :=
  if recip then Complex.log (1-z⁻¹)+Complex.log z else Complex.log (1-z)

/-- Dilogarithmic correction paired with `complexLetterLog`. -/
def complexLetterDilog (recip : Bool) (z : ℂ) : ℂ :=
  if recip then Heads.complexPolyLog 2 z⁻¹+(Complex.log z)^2/2
  else -Heads.complexPolyLog 2 z

/-- Either fixed formula has the required pair of derivatives on its
own open guard. Its guard never selects a different formula mid-proof. -/
theorem complex_distinct_letter_on_chart {T : ℂ → ℂ} {x τ a r : ℂ}
    (hT : HasDerivAt T τ x) (hr : r ≠ a) (ha : T x ≠ a) (hb : T x ≠ r)
    (recip : Bool) (hZ : (T x-a)/(r-a) ∈ complexLetterChartDomain recip) :
    let Z := fun t => (T t-a)/(r-a)
    HasDerivAt (fun t => complexLetterLog recip (Z t)) (τ/(T x-r)) x ∧
    HasDerivAt (fun t => complexLetterDilog recip (Z t))
      (complexLetterLog recip (Z x)*τ/(T x-a)) x := by
  cases recip
  · simpa only [complexLetterLog, complexLetterDilog, Bool.false_eq_true, if_false]
      using complex_direct_letter hT hr ha hZ.2
  · obtain ⟨_, hZI, hZL⟩ := hZ
    have hE := complex_pole_log_chart hT ha
    have hB := reciprocal_log_slope hT hr ha hb
      (Complex.hasDerivAt_log (one_sub_slit hZI)) (Complex.hasDerivAt_log hZL)
    have hG := distinct_pole_reciprocal_holds_complex (gamma := 0) hT hr ha hE hZI hZL
    exact ⟨hB, by simpa only [complexLetterLog, complexLetterDilog, ite_true, zero_mul,
      sub_zero] using hG⟩

/-- The direct and reciprocal letter guards jointly cover all regular
letters. The selected formula stays regular on an open neighborhood. -/
theorem complex_distinct_letter_chart {T : ℂ → ℂ} {x τ a r : ℂ}
    (hT : HasDerivAt T τ x) (hr : r ≠ a) (ha : T x ≠ a) (hb : T x ≠ r) :
    ∃ recip : Bool,
      let Z := fun t => (T t-a)/(r-a)
      (∀ᶠ t in nhds x, Z t ∈ complexLetterChartDomain recip) ∧
      HasDerivAt (fun t => complexLetterLog recip (Z t)) (τ/(T x-r)) x ∧
      HasDerivAt (fun t => complexLetterDilog recip (Z t))
        (complexLetterLog recip (Z x)*τ/(T x-a)) x := by
  obtain ⟨recip, hChart⟩ := complex_letter_chart_neighborhood hT.continuousAt hr ha hb
  exact ⟨recip, hChart, complex_distinct_letter_on_chart hT hr ha hb recip hChart.self_of_nhds⟩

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
    · obtain ⟨recip, _, hB,hG⟩ := complex_distinct_letter_chart hT hja ha (hr j hj)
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

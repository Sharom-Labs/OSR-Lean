module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_04.ComplexBaseCoverage
public import OSR.RubiExtension.Chapter03.Section03_04.WorkPrimitiveCoverage
import OSR.RubiExtension.Chapter03.Section03_04.WorkOrderCoverage
import OSR.RubiExtension.Chapter03.Section03_04.RealWorkPrimitiveCoverage

@[expose] public noncomputable section

/-! # Odd-half-integer orders: Q1, the resonance bypass, and Q2 -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem raise_monomial_score_decreases {m k : ℤ} (hm : m < -1) :
    monomialScore (m+2) k < monomialScore m k := by
  unfold monomialScore monomialDistance
  split <;> split <;> omega

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

/-- The `k`th odd half-integer order; zero indexes the inverse square root. -/
def oddPowerExponent (K : Type) [Field K] (k : ℤ) : K := (k : K)-1/2

private theorem exponent_succ (k : ℤ) : oddPowerExponent K (k+1) = oddPowerExponent K k + 1 := by
  unfold oddPowerExponent; push_cast; ring

private theorem exponent_pred (k : ℤ) : oddPowerExponent K (k-1) = oddPowerExponent K k - 1 := by
  unfold oddPowerExponent; push_cast; ring

private theorem exponent_defined (laws : PowerDerivativeLaws I P) {q : K}
    (hq : P.powDefined q (-1/2)) (k : ℤ) : P.powDefined q (oddPowerExponent K k) := by
  convert laws.shift_defined q (-1/2) k hq using 2 <;> unfold oddPowerExponent <;> ring

private theorem up_divisor {f : K} (hf : f ≠ 0) {k : ℤ} (hk : k < 0) :
    2*(oddPowerExponent K k+1)*f ≠ 0 := by
  rw [show 2*(oddPowerExponent K k+1) = ((2*k+1 : ℤ) : K) by unfold oddPowerExponent; push_cast; ring]
  exact mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hf

private theorem down_divisor {k m : ℤ} (hk : 0 < k) (hm : -1 ≤ m) :
    (m : K)+1+2*oddPowerExponent K k ≠ 0 := by
  rw [show (m : K)+1+2*oddPowerExponent K k = ((m+2*k : ℤ) : K) by unfold oddPowerExponent; push_cast; ring]
  exact Int.cast_ne_zero.mpr (by omega)

private theorem lower_divisor {g : K} (hg : g ≠ 0) {k m : ℤ} (hm : m+2*k ≠ 0) :
    (((m-1 : ℤ) : K)+2*(oddPowerExponent K k+1))*g ≠ 0 := by
  rw [show ((m-1 : ℤ) : K)+2*(oddPowerExponent K k+1) = ((m+2*k : ℤ) : K) by unfold oddPowerExponent; push_cast; ring]
  exact mul_ne_zero (Int.cast_ne_zero.mpr hm) hg

private theorem first_divisor {g : K} (hg : g ≠ 0) (k : ℤ) : g*(oddPowerExponent K k+1) ≠ 0 := by
  refine mul_ne_zero hg ?_
  intro he
  have h : 2*(oddPowerExponent K k+1) = ((2*k+1 : ℤ) : K) := by unfold oddPowerExponent; push_cast; ring
  rw [he, mul_zero] at h
  exact (Int.cast_ne_zero.mpr (by omega)) h.symm

section Bare

variable (laws : PowerDerivativeLaws I P) {f g x : K}
variable (hq : P.powDefined (quadratic f g x) (-1/2))
include laws hq

omit laws hq in
private theorem solve_bare {F U : K → K} {A C d e : K}
    (ha : A ≠ 0) (hF : HasDerivAt F (A*d+C*e) x) (hU : HasDerivAt U e x) :
    ∃ V, HasDerivAt V d x := by
  refine ⟨_, ((hF.sub (hU.const_mul C)).div_const A).congr_deriv ?_⟩
  apply (div_eq_iff ha).2
  ring

private theorem bare_raise (hf : f ≠ 0) (m k : ℤ) (hk : k < 0) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hs : ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K (k+1)) m x) x) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x) x := by
  obtain ⟨U, hU⟩ := hs
  rw [exponent_succ] at hU
  have h := (bare_root_boundary (m := m) laws (laws.defined_add_one (exponent_defined laws hq k)) hx).neg
  simp only [add_sub_cancel_right] at h
  refine solve_bare (C := -((m : K)+1+2*(oddPowerExponent K k+1))) (up_divisor hf hk) (h.congr_deriv ?_) hU
  ring

private theorem bare_lift_radical (hf : f ≠ 0) (m : ℤ) (hm : -1 ≤ m) (hx : x ≠ 0 ∨ 0 ≤ m)
    (base : ∃ U, HasDerivAt U (weight P f g (-1/2) m x) x) (k : ℤ) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x) x := by
  rcases radical_dispatch k with ⟨hk, hd⟩ | ⟨hk, hd⟩ | hk
  · obtain ⟨U, hU⟩ := bare_lift_radical hf m hm hx base (k-1)
    rw [exponent_pred] at hU
    have h := bare_root_boundary (m := m) laws (exponent_defined laws hq k) hx
    refine solve_bare (C := -(2*oddPowerExponent K k*f)) (down_divisor hk hm) (h.congr_deriv ?_) hU
    ring
  · exact bare_raise laws hq hf m k hk hx (bare_lift_radical hf m hm hx base (k+1))
  · subst k
    rw [show oddPowerExponent K 0 = -1/2 by unfold oddPowerExponent; push_cast; ring]
    exact base
termination_by radicalDistance k

/-- The odd half-power lattice of bare integrals needs only the elementary
even and reciprocal half-power bases. No weighted-log child is used. -/
theorem bare_odd_order_covers_of_bases (hf : f ≠ 0) (hg : g ≠ 0)
    (evenBase : ∃ U, HasDerivAt U (weight P f g (-1/2) 0 x) x)
    (poleBase : x ≠ 0 → ∃ U, HasDerivAt U (weight P f g (-1/2) (-1) x) x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x) x := by
  rcases monomial_dispatch m with ⟨hm, hd⟩ | ⟨hm, hd⟩ | hm | hm | hm
  · by_cases he : m+2*k = 0
    · have hk : k < 0 := by omega
      exact bare_raise laws hq hf m k hk hx
        (bare_odd_order_covers_of_bases hf hg evenBase poleBase m (k+1) hx)
    · obtain ⟨U, hU⟩ := bare_odd_order_covers_of_bases hf hg evenBase poleBase (m-2) k (.inr (by omega))
      have ej : m-1+1 = m := by omega
      have ei : m-1-1 = m-2 := by omega
      have h := bare_order_boundary (j := m-1) laws (exponent_defined laws hq k) (.inr (by omega))
      rw [ej,ei] at h
      exact solve_bare (lower_divisor hg he) h hU
  · have hx₀ := hx.resolve_right (by omega)
    obtain ⟨U, hU⟩ := bare_odd_order_covers_of_bases hf hg evenBase poleBase (m+2) k (.inl hx₀)
    have ej : m+1-1 = m := by omega
    have ei : m+1+1 = m+2 := by omega
    have hn : (((m+1 : ℤ) : K))*f ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hf
    have h := bare_order_boundary (j := m+1) laws (exponent_defined laws hq k) (.inl hx₀)
    rw [ej,ei] at h
    exact solve_bare (C := (((m+1 : ℤ) : K)+2*(oddPowerExponent K k+1))*g) hn
      (h.congr_deriv (by ring)) hU
  · subst m
    have hx₀ := hx.resolve_right (by decide)
    exact bare_lift_radical laws hq hf (-1) (by decide) hx (poleBase hx₀) k
  · subst m
    exact bare_lift_radical laws hq hf 0 (by decide) hx evenBase k
  · subst m
    have hL : HasDerivAt (fun _ : K => (1 : K)) (2*0*g*x/quadratic f g x) x := by
      simpa using hasDerivAt_const x (1 : K)
    have h := first_order laws (exponent_defined laws hq k) (first_divisor hg k) hL
    exact ⟨_, h.congr_deriv (by rw [mul_one])⟩
termination_by monomialScore m (2*k-1)
decreasing_by
  · have eq : 2*(k+1)-1 = 2*k-1+2 := by omega
    rw [eq]
    exact (resonance_score_decreases (k := 2*k-1) hm (by omega)).1
  · exact lower_monomial_score_decreases hm
  · exact raise_monomial_score_decreases hm

end Bare

section Steps

variable (laws : PowerDerivativeLaws I P) {f g x β : K} {L : K → K}
variable (hq : P.powDefined (quadratic f g x) (-1/2))
variable (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x)
include laws hq hL

private theorem raise_root (hf : f ≠ 0) (m k : ℤ) (hk : k < 0) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hU : ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K (k+1)) m x * L x) x)
    (hV : ∃ V, HasDerivAt V (weight P f g (oddPowerExponent K (k+1)) m x) x)
    (hW : ∃ W, HasDerivAt W (weight P f g (oddPowerExponent K k) m x) x) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x * L x) x := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨V, hV⟩ := hV
  obtain ⟨W, hW⟩ := hW
  rw [exponent_succ] at hU hV
  exact ⟨_, root_up laws (exponent_defined laws hq k) hx (up_divisor hf hk) hL hU hV hW⟩

private theorem lower_root (m k : ℤ) (hk : 0 < k) (hm : -1 ≤ m) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hU : ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K (k-1)) m x * L x) x)
    (hV : ∃ V, HasDerivAt V (weight P f g (oddPowerExponent K k) m x) x)
    (hW : ∃ W, HasDerivAt W (weight P f g (oddPowerExponent K (k-1)) m x) x) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x * L x) x := by
  obtain ⟨U, hU⟩ := hU
  obtain ⟨V, hV⟩ := hV
  obtain ⟨W, hW⟩ := hW
  rw [exponent_pred] at hU hW
  exact ⟨_, root_down laws (exponent_defined laws hq k) hx (down_divisor hk hm) hL hU hV hW⟩

private theorem lift_radical (hf : f ≠ 0) (m : ℤ) (hm : -1 ≤ m) (hx : x ≠ 0 ∨ 0 ≤ m)
    (base : ∃ U, HasDerivAt U (weight P f g (-1/2) m x * L x) x)
    (bare : ∀ k : ℤ, ∃ V, HasDerivAt V (weight P f g (oddPowerExponent K k) m x) x)
    (k : ℤ) : ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x * L x) x := by
  rcases radical_dispatch k with ⟨hk, hd⟩ | ⟨hk, hd⟩ | hk
  · exact lower_root laws hq hL m k hk hm hx
      (lift_radical hf m hm hx base bare (k-1)) (bare k) (bare (k-1))
  · exact raise_root laws hq hL hf m k hk hx
      (lift_radical hf m hm hx base bare (k+1)) (bare (k+1)) (bare k)
  · subst k
    rw [show oddPowerExponent K 0 = -1/2 by unfold oddPowerExponent; push_cast; ring]
    exact base
termination_by radicalDistance k

/-- Closure on the odd-half-integer lattice, given the two half-power
logarithmic bases and the bare integrals. The log child of a resonant Q1
step uses one Q2 raise at the same `m`, then resumes Q1. -/
theorem odd_order_covers_of_bases (hf : f ≠ 0) (hg : g ≠ 0)
    (bare : ∀ (n k : ℤ), x ≠ 0 ∨ 0 ≤ n → ∃ V, HasDerivAt V (weight P f g (oddPowerExponent K k) n x) x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m)
    (evenBase : workOrderBase m = 0 → ∃ U, HasDerivAt U (weight P f g (-1/2) 0 x * L x) x)
    (poleBase : workOrderBase m = -1 → x ≠ 0 → ∃ U, HasDerivAt U (weight P f g (-1/2) (-1) x * L x) x) :
    ∃ U, HasDerivAt U (weight P f g (oddPowerExponent K k) m x * L x) x := by
  rcases monomial_dispatch m with ⟨hm, hd⟩ | ⟨hm, hd⟩ | hm | hm | hm
  · by_cases he : m+2*k = 0
    · have hk : k < 0 := by omega
      exact raise_root laws hq hL hf m k hk hx
        (odd_order_covers_of_bases hf hg bare m (k+1) hx evenBase poleBase)
        (bare m (k+1) hx) (bare m k hx)
    · obtain ⟨U, hU⟩ := odd_order_covers_of_bases hf hg bare (m-2) k (.inr (by omega))
        (fun he => evenBase ((lower_preserves_base hm).symm.trans he))
        (fun he => poleBase ((lower_preserves_base hm).symm.trans he))
      obtain ⟨V, hV⟩ := bare m k hx
      have ej : m-1+1 = m := by omega
      have ei : m-1-1 = m-2 := by omega
      have h := order_down laws (j := m-1) (by omega) (exponent_defined laws hq k) (lower_divisor hg he) hL
        (by rwa [ei]) (by rwa [ej]) (U := U) (V := V)
      exact ⟨_, by simpa only [ej] using h⟩
  · have hx₀ := hx.resolve_right (by omega)
    obtain ⟨U, hU⟩ := odd_order_covers_of_bases hf hg bare (m+2) k (.inl hx₀)
      (fun he => evenBase ((raise_preserves_base hm).symm.trans he))
      (fun he => poleBase ((raise_preserves_base hm).symm.trans he))
    obtain ⟨V, hV⟩ := bare (m+2) k (.inl hx₀)
    have ej : m+1-1 = m := by omega
    have ei : m+1+1 = m+2 := by omega
    have hn : (((m+1 : ℤ) : K))*f ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hf
    have h := order_up laws (j := m+1) (exponent_defined laws hq k) hx₀ hn hL
      (by rwa [ei]) (by rwa [ei]) (U := U) (V := V)
    exact ⟨_, by simpa only [ej] using h⟩
  · subst m
    have hx₀ := hx.resolve_right (by decide)
    exact lift_radical laws hq hL hf (-1) (by decide) hx (poleBase (by decide) hx₀) (fun k => bare (-1) k hx) k
  · subst m
    exact lift_radical laws hq hL hf 0 (by decide) hx (evenBase (by decide)) (fun k => bare 0 k hx) k
  · subst m
    exact ⟨_, first_order laws (exponent_defined laws hq k) (first_divisor hg k) hL⟩
termination_by monomialScore m (2*k-1)
decreasing_by
  · have eq : 2*(k+1)-1 = 2*k-1+2 := by omega
    rw [eq]
    exact (resonance_score_decreases (k := 2*k-1) hm (by omega)).1
  · exact lower_monomial_score_decreases hm
  · exact raise_monomial_score_decreases hm

end Steps

/-- On the complex source chart, both half-power log bases are available.
The only remaining inputs are the bare-weight continuations. -/
theorem odd_order_covers_from_bare_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    let B := fun n k => weight PowerExtension.complex f g (oddPowerExponent ℂ k) n
    (∀ n k : ℤ, x ≠ 0 ∨ 0 ≤ n → ∃ V, HasDerivAt V (B n k x) x) →
    ∀ m k : ℤ, x ≠ 0 ∨ 0 ≤ m → ∃ U, HasDerivAt U (B m k x * L x) x := by
  dsimp only
  intro bare m k hx
  let L := logFactor PowerExtension.complex Complex.log a b c d f g p
  have dl := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  refine odd_order_covers_of_bases (β := b*p) PowerDerivativeLaws.complex (.inl hQ)
    (dl.congr_deriv (by ring)) hf hg bare m k hx ?_ ?_
  · intro _
    obtain ⟨_, _, _, _, h⟩ := even_complex_chart_covers a b c d f g p x hf hg hQ hD hW
    refine ⟨_, h.congr_deriv ?_⟩
    change L x / ComplexFunctions.sqrt (quadratic f g x) = x^(0 : ℤ) *
      (quadratic f g x)^(-1/2 : ℂ) * L x
    rw [zpow_zero, show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    change L x / ComplexFunctions.sqrt (quadratic f g x) =
      1 * (ComplexFunctions.sqrt (quadratic f g x))⁻¹ * L x
    ring
  · intro _ hx
    obtain ⟨_, _, _, h⟩ := reciprocal_complex_chart_covers a b c d f g p x hf hg hx hQ hD hW
    refine ⟨_, h.congr_deriv ?_⟩
    change L x / (x * ComplexFunctions.sqrt (quadratic f g x)) = x^(-1 : ℤ) *
      (quadratic f g x)^(-1/2 : ℂ) * L x
    rw [zpow_neg, zpow_one, show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    change L x / (x * ComplexFunctions.sqrt (quadratic f g x)) =
      x⁻¹ * (ComplexFunctions.sqrt (quadratic f g x))⁻¹ * L x
    ring

/-- The complex bare odd-half-power lattice on a regular radical chart. -/
theorem bare_odd_order_covers_complex (f g x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g (oddPowerExponent ℂ k) m x) x := by
  have hd : PowerExtension.complex.powDefined (1*quadratic f g x) 0 := .inl (by rwa [one_mul])
  have hw : logArgument PowerExtension.complex 1 1 f g 0 x ∈ Complex.slitPlane := by
    simp [logArgument, PowerExtension.complex]
  have half (n : ℤ) (hn : x ≠ 0 ∨ 0 ≤ n) :
      ∃ U, HasDerivAt U (weight PowerExtension.complex f g (-1/2) n x) x := by
    obtain ⟨U, hU⟩ := work_half_power_covers_complex 1 0 1 1 f g 0 x hf hg hQ hd hw n hn
    refine ⟨U, hU.congr_deriv ?_⟩
    simp only [logFactor, zero_mul, add_zero, mul_one]
    change _ = x^n * (quadratic f g x)^(-1/2 : ℂ)
    rw [show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    rfl
  exact bare_odd_order_covers_of_bases PowerDerivativeLaws.complex (.inl hQ) hf hg
    (half 0 (.inr le_rfl)) (fun h => half (-1) (.inl h)) m k hx

/-- Complex local closure of the nondegenerate odd-half-integer family,
including Q1 resonance and both orientations of Q2. -/
theorem odd_order_covers_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g (oddPowerExponent ℂ k) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  exact odd_order_covers_from_bare_complex a b c d f g p x hf hg hQ hD hW
    (bare_odd_order_covers_complex f g x hf hg hQ) m k hx

/-- Real local closure of the odd-half-integer family wherever the
terminal half-power logarithmic base is real. Bare terms are closed
for every sign on the regular real root domain. -/
theorem odd_order_covers_real (a b c d f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : 0 < quadratic f g x)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m)
    (hEven : workOrderBase m = 0 → 0 < g) (hPole : workOrderBase m = -1 → 0 < f) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (oddPowerExponent ℝ k) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  obtain ⟨h₀, hp⟩ := real_bare_half_power_bases f g x hf hg hQ
  have dl := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  exact odd_order_covers_of_bases (β := b*p) PowerDerivativeLaws.real (.inl hQ)
    (dl.congr_deriv (by ring)) hf hg (bare_odd_order_covers_of_bases PowerDerivativeLaws.real
      (.inl hQ) hf hg h₀ hp) m k hx
    (fun he => real_even_log_base a b c d f g p x hf (hEven he) hQ hD hW)
    (fun he hx => real_pole_log_base a b c d f g p x (hPole he) hg hQ hx hD hW)

end OSR.RubiExtension.Logarithms

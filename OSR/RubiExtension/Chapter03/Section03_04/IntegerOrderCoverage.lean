module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_04.RationalIntegerBases
import OSR.RubiExtension.Chapter03.Section03_04.RealRationalIntegerBases

@[expose] public noncomputable section

/-! # Integer quadratic orders and the rational terminal weights -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem integer_radical_induction {A : ℤ → Prop}
    (down : ∀ k : ℤ, 0 < k → A (k-1) → A k)
    (up : ∀ k : ℤ, k < -1 → A (k+1) → A k)
    (zero : A 0) (pole : A (-1)) (k : ℤ) : A k := by
  by_cases hk : 0 < k
  · exact down k hk (integer_radical_induction down up zero pole (k-1))
  · by_cases hk' : k < -1
    · exact up k hk' (integer_radical_induction down up zero pole (k+1))
    · have : k = 0 ∨ k = -1 := by omega
      rcases this with rfl | rfl
      · exact zero
      · exact pole
termination_by k.natAbs
decreasing_by all_goals omega

private theorem integer_radical_induction_at_base {A : ℤ → Prop}
    (down : ∀ k : ℤ, 0 < k → A (k-1) → A k)
    (up : ∀ k : ℤ, k < -1 → A (k+1) → A k)
    (zero : A 0) (k : ℤ) (pole : k < 0 → A (-1)) : A k := by
  refine integer_radical_induction (A := fun k => (k < 0 → A (-1)) → A k) ?_ ?_
    (fun _ => zero) (fun h => h (by decide)) k pole
  · intro k hk h _
    exact down k hk (h (by omega))
  · intro k hk h hp
    exact up k hk (h (fun _ => hp (by omega)))

private theorem integer_monomial_induction {A : ℤ → ℤ → Prop} (atZero : Prop)
    (down : ∀ m k : ℤ, 1 < m → m+2*k+1 ≠ 0 → (¬atZero ∨ 0 ≤ m) → A (m-2) k → A m k)
    (up : ∀ m k : ℤ, m < -1 → ¬atZero → A (m+2) k → A m k)
    (resonance : ∀ m k : ℤ, 1 < m → k < -1 → (¬atZero ∨ 0 ≤ m) → A m (k+1) → A m k)
    (even : ∀ k, A 0 k) (reciprocal : ∀ k, ¬atZero → A (-1) k) (first : ∀ k, A 1 k)
    (m k : ℤ) (hx : ¬atZero ∨ 0 ≤ m) : A m k := by
  rcases monomial_dispatch m with ⟨hm, _⟩ | ⟨hm, _⟩ | hm | hm | hm
  · by_cases he : m+2*k+1 = 0
    · exact resonance m k hm (by omega) hx
        (integer_monomial_induction atZero down up resonance even reciprocal first m (k+1) hx)
    · exact down m k hm he hx
        (integer_monomial_induction atZero down up resonance even reciprocal first (m-2) k (.inr (by omega)))
  · have hn := hx.resolve_right (by omega)
    exact up m k hm hn
      (integer_monomial_induction atZero down up resonance even reciprocal first (m+2) k (.inl hn))
  · subst m; exact reciprocal k (hx.resolve_right (by decide))
  · subst m; exact even k
  · subst m; exact first k
termination_by monomialScore m (2*k)
decreasing_by
  · have eq : 2*(k+1) = 2*k+2 := by omega
    rw [eq]
    exact (resonance_score_decreases (k := 2*k) hm (by omega)).1
  · exact lower_monomial_score_decreases hm
  · unfold monomialScore monomialDistance; split <;> split <;> omega

section Calculus

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}
variable (laws : PowerDerivativeLaws I P) {f g x : K}
variable (hq : quadratic f g x ≠ 0)

private theorem lower_coefficient (hg : g ≠ 0) {m k : ℤ} (he : m+2*k+1 ≠ 0) :
    (((m-1 : ℤ) : K)+2*((k : K)+1))*g ≠ 0 := by
  rw [show ((m-1 : ℤ) : K)+2*((k : K)+1) = ((m+2*k+1 : ℤ) : K) by push_cast; ring]
  exact mul_ne_zero (Int.cast_ne_zero.mpr he) hg

private theorem upper_coefficient (hf : f ≠ 0) {m : ℤ} (hm : m < -1) :
    (((m+1 : ℤ) : K))*f ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr (by omega)) hf

private theorem raise_coefficient (hf : f ≠ 0) {k : ℤ} (hk : k < -1) :
    2*((k : K)+1)*f ≠ 0 := by
  rw [← Int.cast_one, ← Int.cast_add]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr (by omega))) hf

private theorem drop_coefficient {m k : ℤ} (hm : -1 ≤ m) (hk : 0 < k) :
    ((m : K)+1+2*(k : K)) ≠ 0 := by
  rw [show (m : K)+1+2*(k : K) = ((m+1+2*k : ℤ) : K) by push_cast; ring]
  exact Int.cast_ne_zero.mpr (by omega)

private theorem first_coefficient (hg : g ≠ 0) {k : ℤ} (hk : k ≠ -1) :
    g*((k : K)+1) ≠ 0 := by
  rw [← Int.cast_one, ← Int.cast_add]
  exact mul_ne_zero hg (Int.cast_ne_zero.mpr (by omega))

omit [CharZero K] in
private theorem solve_child {F U : K → K} {a b d e : K}
    (h : a ≠ 0) (dF : HasDerivAt F (a*d+b*e) x) (dU : HasDerivAt U e x) :
    ∃ V, HasDerivAt V d x := by
  refine ⟨_, ((dF.sub (dU.const_mul b)).div_const a).congr_deriv ?_⟩
  apply (div_eq_iff h).2
  ring

include laws hq

/-- Bare integer-order powers reduce to the indicated rational weights.
All divisions respect the original domain, including at `x=0`. -/
theorem bare_integer_order_covers (hf : f ≠ 0) (hg : g ≠ 0)
    (zeroPole : ∃ U, HasDerivAt U (weight P f g (-1) 0 x) x)
    (poleZero : x ≠ 0 → ∃ U, HasDerivAt U (weight P f g 0 (-1) x) x)
    (polePole : x ≠ 0 → ∃ U, HasDerivAt U (weight P f g (-1) (-1) x) x)
    (firstPole : ∃ U, HasDerivAt U (weight P f g (-1) 1 x) x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) : ∃ U, HasDerivAt U (weight P f g (k : K) m x) x := by
  let B (m k : ℤ) := ∃ U, HasDerivAt U (weight P f g (k : K) m x) x
  have raise (m k : ℤ) (hk : k < -1) (hx : x ≠ 0 ∨ 0 ≤ m) (hU : B m (k+1)) : B m k := by
    obtain ⟨U, hU⟩ := hU
    simp only [Int.cast_add, Int.cast_one] at hU
    have h := (bare_root_boundary (m := m) laws
      (laws.defined_add_one (laws.int_defined _ k hq)) hx).neg
    simp only [add_sub_cancel_right] at h
    exact solve_child (b := -((m : K)+1+2*((k : K)+1))) (raise_coefficient hf hk)
      (h.congr_deriv (by ring)) hU
  have radical (m : ℤ) (hm : -1 ≤ m) (hx : x ≠ 0 ∨ 0 ≤ m)
      (h₀ : B m 0) (hp : B m (-1)) (k : ℤ) : B m k := by
    refine integer_radical_induction (A := B m) ?_ (fun k hk => raise m k hk hx) h₀ hp k
    intro k hk hU
    obtain ⟨U, hU⟩ := hU
    simp only [Int.cast_sub, Int.cast_one] at hU
    have h := bare_root_boundary (m := m) laws (laws.int_defined _ k hq) hx
    exact solve_child (b := -(2*(k : K)*f)) (drop_coefficient hm hk) (h.congr_deriv (by ring)) hU
  refine integer_monomial_induction (A := B) (x = 0) ?_ ?_
    (fun m k _ hk hx => raise m k hk hx) ?_ ?_ ?_ m k hx
  · intro m k hm he hx hU
    obtain ⟨U, hU⟩ := hU
    have h := bare_order_boundary (j := m-1) laws (laws.int_defined _ k hq) (.inr (by omega))
    rw [show m-1+1 = m by omega, show m-1-1 = m-2 by omega] at h
    exact solve_child (lower_coefficient hg he) h hU
  · intro m k hm hx hU
    obtain ⟨U, hU⟩ := hU
    have h := bare_order_boundary (j := m+1) laws (laws.int_defined _ k hq) (.inl hx)
    rw [show m+1+1 = m+2 by omega, show m+1-1 = m by omega] at h
    exact solve_child (b := (((m+1 : ℤ) : K)+2*((k : K)+1))*g) (upper_coefficient hf hm)
      (h.congr_deriv (by ring)) hU
  · intro k
    refine radical 0 (by decide) (.inr le_rfl) ?_ (by simpa only [B, Int.cast_neg, Int.cast_one] using zeroPole) k
    refine ⟨_, (hasDerivAt_id' x).congr_deriv ?_⟩
    rw [weight, laws.pow_int, zpow_zero, zpow_zero, one_mul]
  · intro k hx
    exact radical (-1) (by decide) (.inl hx) (by simpa only [B, Int.cast_zero] using poleZero hx)
      (by simpa only [B, Int.cast_neg, Int.cast_one] using polePole hx) k
  · intro k
    by_cases hk : k = -1
    · subst k; simpa only [B, Int.cast_neg, Int.cast_one] using firstPole
    · have d1 : HasDerivAt (fun _ : K => (1 : K)) (2*0*g*x/quadratic f g x) x := by
        simpa using hasDerivAt_const x (1 : K)
      have h := first_order laws (laws.int_defined _ k hq) (first_coefficient hg hk) d1
      exact ⟨_, h.congr_deriv (by simp)⟩

/-- The integer-order log family reduces to the five terminal weights,
with the two monomial directions and the resonance bypass verified. -/
theorem integer_order_covers_of_bases {L : K → K} {β : K}
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) (hf : f ≠ 0) (hg : g ≠ 0)
    (evenZero : ∃ U, HasDerivAt U (weight P f g 0 0 x * L x) x)
    (poleZero : x ≠ 0 → ∃ U, HasDerivAt U (weight P f g 0 (-1) x * L x) x)
    (polePole : x ≠ 0 → ∃ U, HasDerivAt U (weight P f g (-1) (-1) x * L x) x)
    (firstPole : ∃ U, HasDerivAt U (weight P f g (-1) 1 x * L x) x)
    (bare : ∀ m k : ℤ, x ≠ 0 ∨ 0 ≤ m → ∃ U, HasDerivAt U (weight P f g (k : K) m x) x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m)
    (evenPole : m % 2 = 0 → k < 0 → ∃ U, HasDerivAt U (weight P f g (-1) 0 x * L x) x) : ∃ U, HasDerivAt U (weight P f g (k : K) m x * L x) x := by
  let EP := ∃ U, HasDerivAt U (weight P f g (-1) 0 x * L x) x
  let A (m k : ℤ) := ∃ U, HasDerivAt U (weight P f g (k : K) m x * L x) x
  have raise (m k : ℤ) (hk : k < -1) (hx : x ≠ 0 ∨ 0 ≤ m) (hU : A m (k+1)) : A m k := by
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare m (k+1) hx
    obtain ⟨W, hW⟩ := bare m k hx
    simp only [Int.cast_add, Int.cast_one] at hU hV
    exact ⟨_, root_up laws (laws.int_defined _ k hq) hx (raise_coefficient hf hk) hL hU hV hW⟩
  have radical (m : ℤ) (hm : -1 ≤ m) (hx : x ≠ 0 ∨ 0 ≤ m)
      (h₀ : A m 0) (k : ℤ) (hp : k < 0 → A m (-1)) : A m k := by
    refine integer_radical_induction_at_base (A := A m) ?_ (fun k hk => raise m k hk hx) h₀ k hp
    intro k hk hU
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare m k hx
    obtain ⟨W, hW⟩ := bare m (k-1) hx
    simp only [Int.cast_sub, Int.cast_one] at hU hW
    exact ⟨_, root_down laws (laws.int_defined _ k hq) hx (drop_coefficient hm hk) hL hU hV hW⟩
  refine integer_monomial_induction (A := fun m k => (m % 2 = 0 → k < 0 → EP) → A m k)
    (x = 0) ?_ ?_ ?_ ?_ ?_ ?_ m k hx evenPole
  · intro m k hm he hx hU hp
    obtain ⟨U, hU⟩ := hU (fun he hk => hp (by omega) hk)
    obtain ⟨V, hV⟩ := bare m k hx
    have ej : m-1+1 = m := by omega
    have ei : m-1-1 = m-2 := by omega
    have h := order_down laws (j := m-1) (by omega) (laws.int_defined _ k hq) (lower_coefficient hg he)
      hL (by rwa [ei]) (by rwa [ej]) (U := U) (V := V)
    exact ⟨_, by simpa only [ej] using h⟩
  · intro m k hm hx hU hp
    obtain ⟨U, hU⟩ := hU (fun he hk => hp (by omega) hk)
    obtain ⟨V, hV⟩ := bare (m+2) k (.inl hx)
    have ej : m+1-1 = m := by omega
    have ei : m+1+1 = m+2 := by omega
    have h := order_up laws (j := m+1) (laws.int_defined _ k hq) hx (upper_coefficient hf hm)
      hL (by rwa [ei]) (by rwa [ei]) (U := U) (V := V)
    exact ⟨_, by simpa only [ej] using h⟩
  · intro m k _ hk hx hU hp
    exact raise m k hk hx (hU (fun hm hk => hp hm (by omega)))
  · intro k hp
    exact radical 0 (by decide) (.inr le_rfl) (by simpa only [A, Int.cast_zero] using evenZero)
      k (fun hk => by simpa only [A, Int.cast_neg, Int.cast_one] using hp (by decide) hk)
  · intro k hx _
    exact radical (-1) (by decide) (.inl hx) (by simpa only [A, Int.cast_zero] using poleZero hx)
      k (fun _ => by simpa only [A, Int.cast_neg, Int.cast_one] using polePole hx)
  · intro k _
    by_cases hk : k = -1
    · subst k; simpa only [A, Int.cast_neg, Int.cast_one] using firstPole
    · exact ⟨_, first_order laws (laws.int_defined _ k hq) (first_coefficient hg hk) hL⟩

private def RationalTerminals (L : K → K) (f g x : K) (needPole : Prop) : Prop :=
    (∃ U, HasDerivAt U (L x) x) ∧
    (needPole → ∃ U, HasDerivAt U (L x/quadratic f g x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/x) x) ∧
    (x ≠ 0 → ∃ U, HasDerivAt U (L x/(x*quadratic f g x)) x) ∧
    (∃ U, HasDerivAt U (x*L x/quadratic f g x) x)

private theorem integer_order_from_rational_terminals {L : K → K} {β : K}
    (hL : HasDerivAt L (2*β*g*x/quadratic f g x) x) (hf : f ≠ 0) (hg : g ≠ 0)
    (bare : RationalTerminals (fun _ => 1) f g x True)
    (m k : ℤ) (terminals : RationalTerminals L f g x (m % 2 = 0 ∧ k < 0)) (hx : x ≠ 0 ∨ 0 ≤ m) : ∃ U, HasDerivAt U (weight P f g (k : K) m x * L x) x := by
  have pow0 : P.pow (quadratic f g x) 0 = 1 := by
    rw [← Int.cast_zero (R := K), laws.pow_int, zpow_zero]
  have powM : P.pow (quadratic f g x) (-1) = (quadratic f g x)⁻¹ := by
    rw [← Int.cast_one (R := K), ← Int.cast_neg, laws.pow_int, zpow_neg, zpow_one]
  have e₀ : weight P f g 0 0 x * L x = L x := by simp [weight,pow0]
  have e₁ : weight P f g (-1) 0 x * L x = L x/quadratic f g x := by
    rw [weight,powM,zpow_zero]; ring
  have e₂ : weight P f g 0 (-1) x * L x = L x/x := by
    rw [weight,pow0,zpow_neg,zpow_one]; ring
  have e₃ : weight P f g (-1) (-1) x * L x = L x/(x*quadratic f g x) := by
    rw [weight,powM,zpow_neg,zpow_one]; ring
  have e₄ : weight P f g (-1) 1 x * L x = x*L x/quadratic f g x := by
    rw [weight,powM,zpow_one]; ring
  have b₁ : weight P f g (-1) 0 x = 1/quadratic f g x := by rw [weight,powM,zpow_zero,one_mul,one_div]
  have b₂ : weight P f g 0 (-1) x = 1/x := by rw [weight,pow0,zpow_neg,zpow_one,mul_one,one_div]
  have b₃ : weight P f g (-1) (-1) x = 1/(x*quadratic f g x) := by
    rw [weight,powM,zpow_neg,zpow_one]; ring
  have b₄ : weight P f g (-1) 1 x = x*1/quadratic f g x := by rw [weight,powM,zpow_one]; ring
  rcases terminals with ⟨t₀,t₁,t₂,t₃,t₄⟩
  rcases bare with ⟨_,w₁,w₂,w₃,w₄⟩
  have bare' := bare_integer_order_covers laws hq hf hg
    (by simpa only [b₁] using w₁ trivial) (fun h => by simpa only [b₂] using w₂ h)
    (fun h => by simpa only [b₃] using w₃ h) (by simpa only [b₄] using w₄)
  exact integer_order_covers_of_bases laws hq hL hf hg
    (by simpa only [e₀] using t₀)
    (fun h => by simpa only [e₂] using t₂ h) (fun h => by simpa only [e₃] using t₃ h)
    (by simpa only [e₄] using t₄) bare' m k hx
    (fun hm hk => by simpa only [e₁] using t₁ ⟨hm,hk⟩)

end Calculus

/-- Local rational closure over ℂ.
For integer quadratic orders no square-root or quadratic power cut is imposed. -/
theorem integer_order_covers_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.complex f g (k : ℂ) m x *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
  have hd := hasDerivAt_logFactor_complex (a := a) (b := b) hD hW
  have hL : HasDerivAt (logFactor PowerExtension.complex Complex.log a b c d f g p)
      (2*(b*p)*g*x/quadratic f g x) x := hd.congr_deriv (by ring)
  have d1 : HasDerivAt (fun _ : ℂ => (1 : ℂ)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : ℂ)
  obtain ⟨t₀,t₁,t₂,t₃⟩ := complex_quadratic_integer_bases hf hg hQ hL
  obtain ⟨b₀,b₁,b₂,b₃⟩ := complex_quadratic_integer_bases hf hg hQ d1
  have t₄ := complex_quadratic_log_first_pole_covers hg hQ hL
  have b₄ := complex_quadratic_log_first_pole_covers hg hQ d1
  exact integer_order_from_rational_terminals PowerDerivativeLaws.complex hQ hL hf hg
    ⟨b₀,fun _ => b₁,b₂,b₃,b₄⟩ m k ⟨t₀,fun _ => t₁,t₂,t₃,t₄⟩ hx

/-- Real integer-order closure on all signs except the even monomial,
negative quadratic orders with a varying log and nonreal letters. Integer quadratic orders
do not impose a square-root cut or a sign condition on `Q`. -/
theorem integer_order_covers_real (a b c d f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ≠ 0)
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x)
    (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) (hfg : m % 2 = 0 → k < 0 → 0 < -f/g ∨ b*p = 0) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (k : ℝ) m x *
      logFactor PowerExtension.real Real.log a b c d f g p x) x := by
  have hd := hasDerivAt_logFactor_real (a := a) (b := b) hD hW
  have hL : HasDerivAt (logFactor PowerExtension.real Real.log a b c d f g p)
      (2*(b*p)*g*x/quadratic f g x) x := hd.congr_deriv (by ring)
  have d1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : ℝ)
  obtain ⟨t₀,t₂,t₃,t₄⟩ := real_quadratic_integer_partial_bases hf hg hQ hL
  obtain ⟨b₀,b₂,b₃,b₄⟩ := real_quadratic_integer_partial_bases hf hg hQ d1
  have b₁ := real_quadratic_bare_reciprocal_covers hf hg hQ
  have t₁ : m % 2 = 0 ∧ k < 0 → ∃ U, HasDerivAt U
      (logFactor PowerExtension.real Real.log a b c d f g p x/quadratic f g x) x :=
      by
    intro h
    rcases hfg h.1 h.2 with hr | hb
    · exact real_quadratic_log_reciprocal_covers hr hg hQ hL
    · obtain ⟨J, dJ⟩ := b₁
      rw [hb] at hL
      refine ⟨_, (hL.mul dJ).congr_deriv ?_⟩
      ring
  exact integer_order_from_rational_terminals PowerDerivativeLaws.real hQ hL hf hg
    ⟨b₀,fun _ => b₁,b₂,b₃,b₄⟩ m k ⟨t₀,t₁,t₂,t₃,t₄⟩ hx

/-- Real bare integer weights have no root-letter or logarithm guard.
An erased or stationary log can use this on its original source domain. -/
theorem bare_integer_order_covers_real (f g x : ℝ) (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : quadratic f g x ≠ 0) (m k : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (weight PowerExtension.real f g (k : ℝ) m x) x := by
  have d1 : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (2*0*g*x/quadratic f g x) x := by
    simpa using hasDerivAt_const x (1 : ℝ)
  obtain ⟨b₀,b₂,b₃,b₄⟩ := real_quadratic_integer_partial_bases hf hg hQ d1
  have b₁ := real_quadratic_bare_reciprocal_covers hf hg hQ
  simpa only [mul_one] using integer_order_from_rational_terminals PowerDerivativeLaws.real hQ d1 hf hg
    ⟨b₀,fun _ => b₁,b₂,b₃,b₄⟩ m k ⟨b₀,fun _ => b₁,b₂,b₃,b₄⟩ hx

/-- The complex integer-order chart admits a negative inner quadratic at
`x=0` when the log uses an even integer power. This order also exercises
the Q1 resonance `3+2*(-2)+1=0`. -/
theorem integer_order_resonance_example_complex :
    ∃ U : ℂ → ℂ, HasDerivAt U (weight PowerExtension.complex (-1) 1 (-2) 3 0 *
      logFactor PowerExtension.complex Complex.log 0 1 1 1 (-1) 1 2 0) 0 := by
  have hQ : quadratic (-1 : ℂ) 1 0 ≠ 0 := by norm_num [quadratic]
  have hd : PowerExtension.complex.powDefined (1 * quadratic (-1 : ℂ) 1 0) 2 := by
    simpa using PowerDerivativeLaws.complex.int_defined (quadratic (-1 : ℂ) 1 0) 2 hQ
  have hw : logArgument PowerExtension.complex 1 1 (-1) 1 2 0 ∈ Complex.slitPlane := by
    have he : logArgument PowerExtension.complex 1 1 (-1) 1 2 0 = 1 := by
      simp only [logArgument, one_mul]
      rw [← Int.cast_ofNat (R := ℂ), PowerDerivativeLaws.complex.pow_int]
      norm_num [quadratic]
    rw [he]; simp
  simpa only [Int.cast_neg, Int.cast_ofNat] using integer_order_covers_complex 0 1 1 1 (-1) 1 2 0
    (by norm_num) (by norm_num) hQ hd hw 3 (-2) (.inr (by decide))

/-- For `Q=1+x²` the real origin pole also closes negative odd orders,
without a real interpretation of the conjugate roots. -/
theorem integer_order_conjugate_odd_example_real :
    ∃ U : ℝ → ℝ, HasDerivAt U (weight PowerExtension.real 1 1 (-2) (-3) 1 *
      logFactor PowerExtension.real Real.log 0 1 1 1 1 1 1 1) 1 := by
  have hQ : 0 < quadratic (1 : ℝ) 1 1 := by norm_num [quadratic]
  have hD : PowerExtension.real.powDefined (1*quadratic (1 : ℝ) 1 1) 1 := .inl (by rwa [one_mul])
  have hW : 0 < logArgument PowerExtension.real 1 1 1 1 1 1 := by
    norm_num [logArgument, PowerExtension.real, quadratic]
  simpa only [Int.cast_neg, Int.cast_ofNat] using integer_order_covers_real 0 1 1 1 1 1 1 1
    (by norm_num) (by norm_num) hQ.ne' hD hW (-3) (-2) (.inl (by norm_num))
    (fun he _ => False.elim (by omega))

end OSR.RubiExtension.Logarithms

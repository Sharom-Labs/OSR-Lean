module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.WorkOrderCoverage
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_04.ComplexBaseCoverage

@[expose] public noncomputable section

/-! # Lifting the three half-power bases along the Q1 reductions -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower

private theorem lift_work_order {P : ℤ → Prop} (atZero : Prop)
    (lower : ∀ m : ℤ, 1 < m → P (m-2) → P m)
    (raise : ∀ m : ℤ, m < -1 → ¬ atZero → P (m+2) → P m)
    (evenBase : P 0) (oddBase : P 1) (poleBase : ¬ atZero → P (-1))
    (m : ℤ) (hx : ¬ atZero ∨ 0 ≤ m) : P m := by
  rcases monomial_dispatch m with ⟨hm, hd⟩ | ⟨hm, hd⟩ | hm | hm | hm
  · exact lower m hm (lift_work_order atZero lower raise evenBase oddBase poleBase (m-2) (.inr (by omega)))
  · have hn : ¬ atZero := hx.resolve_right (by omega)
    exact raise m hm hn (lift_work_order atZero lower raise evenBase oddBase poleBase (m+2) (.inl hn))
  · subst m; exact poleBase (hx.resolve_right (by omega))
  · subst m; exact evenBase
  · subst m; exact oddBase
termination_by monomialDistance m

private theorem lift_at_work_base {P : ℤ → Prop} (atZero : Prop)
    (lower : ∀ m : ℤ, 1 < m → P (m-2) → P m)
    (raise : ∀ m : ℤ, m < -1 → ¬ atZero → P (m+2) → P m)
    (m : ℤ) (hx : ¬ atZero ∨ 0 ≤ m)
    (hbase : (¬ atZero ∨ 0 ≤ workOrderBase m) → P (workOrderBase m)) : P m := by
  have h := lift_work_order (P := fun n => workOrderBase n = workOrderBase m → P n) atZero
    (fun n hn hs he => lower n hn (hs ((lower_preserves_base hn).trans he)))
    (fun n hn hx hs he => raise n hn hx (hs ((raise_preserves_base hn).trans he)))
  refine h ?_ ?_ ?_ m hx rfl
  · intro he
    have he' : 0 = workOrderBase m := by simpa [workOrderBase] using he
    rw [← he'] at hbase
    exact hbase (.inr le_rfl)
  · intro he
    have he' : 1 = workOrderBase m := by simpa [workOrderBase] using he
    rw [← he'] at hbase
    exact hbase (.inr (by decide))
  · intro hn he
    have he' : -1 = workOrderBase m := by simpa [workOrderBase] using he
    rw [← he'] at hbase
    exact hbase (.inl hn)

/-- The Q1 route closes at every admissible monomial order, given the two
half-power charts and the released bare children. The odd positive base
is discharged by Q3 rather than assumed. -/
theorem work_monomial_covers_at_base_real (a b c d f g p x : ℝ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : PowerExtension.real.powDefined (quadratic f g x) (-1/2 : ℝ))
    (hD : PowerExtension.real.powDefined (d*quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c d f g p x) :
    let L := logFactor PowerExtension.real Real.log a b c d f g p
    let B := weight PowerExtension.real f g (-1/2 : ℝ)
    (∀ n : ℤ, x ≠ 0 ∨ 0 ≤ n → ∃ V, HasDerivAt V (B n x) x) →
    ∀ m : ℤ, (x ≠ 0 ∨ 0 ≤ m) →
      (workOrderBase m = 0 → ∃ U, HasDerivAt U (B 0 x * L x) x) →
      (workOrderBase m = -1 → x ≠ 0 → ∃ U, HasDerivAt U (B (-1) x * L x) x) →
      ∃ U, HasDerivAt U (B m x * L x) x := by
  dsimp only
  intro bare m hx evenBase poleBase
  let P (n : ℤ) := ∃ U, HasDerivAt U (weight PowerExtension.real f g (-1/2 : ℝ) n x *
    logFactor PowerExtension.real Real.log a b c d f g p x) x
  refine lift_at_work_base (P := P) (x = 0) ?_ ?_ m hx ?_
  · intro n hn hU
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare n (.inr (by omega))
    have ej : n-1+1 = n := by omega
    have ei : n-1-1 = n-2 := by omega
    have hd : (((n-1 : ℤ) : ℝ)+2*((-1/2 : ℝ)+1))*g ≠ 0 := by
      rw [show (((n-1 : ℤ) : ℝ)+2*((-1/2 : ℝ)+1))*g =
          g*((n : ℝ)+2*(-1/2 : ℝ)+1) by push_cast; ring]
      exact work_lower_denominator_ne_zero hg hn
    have h := rubiExtension03_04LowerXOrder_holds_real a b c d f g p (-1/2 : ℝ) x
      (n-1) (by omega) hd hQ hD hW U V (by rwa [ei]) (by rwa [ej])
    exact ⟨_, by simpa only [ej] using h⟩
  · intro n hn hx hU
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare (n+2) (.inl hx)
    have ej : n+1-1 = n := by omega
    have ei : n+1+1 = n+2 := by omega
    have hd : (((n+1 : ℤ) : ℝ))*f ≠ 0 := by
      rw [Int.cast_add, Int.cast_one]
      exact work_raise_denominator_ne_zero hf hn
    have h := rubiExtension03_04RaiseXOrder_holds_real a b c d f g p (-1/2 : ℝ) x
      (n+1) (by omega) hx hd hQ hD hW U V (by rwa [ei]) (by rwa [ei])
    exact ⟨_, by simpa only [ej] using h⟩
  · intro hx
    have hm : workOrderBase m = 0 ∨ workOrderBase m = 1 ∨ workOrderBase m = -1 := by
      unfold workOrderBase
      by_cases h₀ : m % 2 = 0 <;> by_cases h₁ : m < 0 <;> simp [h₀,h₁]
    rcases hm with hm | hm | hm
    · rw [hm]; exact evenBase hm
    · rw [hm]
      have hd : g*((-1/2 : ℝ)+1) ≠ 0 := mul_ne_zero hg (by norm_num)
      exact ⟨_, rubiExtension03_04FirstXOrder_holds_real a b c d f g p (-1/2 : ℝ) x hd hQ hD hW⟩
    · rw [hm] at hx ⊢
      exact poleBase hm (hx.resolve_right (by decide))

/-- The Q1 route closes at every admissible monomial order, given the two
half-power charts and the released bare children. The odd positive base
is discharged by Q3 rather than assumed. -/
theorem work_monomial_covers_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : PowerExtension.complex.powDefined (quadratic f g x) (-1/2 : ℂ))
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    let B := weight PowerExtension.complex f g (-1/2 : ℂ)
    (∃ U, HasDerivAt U (B 0 x * L x) x) →
    (x ≠ 0 → ∃ U, HasDerivAt U (B (-1) x * L x) x) →
    (∀ n : ℤ, x ≠ 0 ∨ 0 ≤ n → ∃ V, HasDerivAt V (B n x) x) →
    ∀ m : ℤ, x ≠ 0 ∨ 0 ≤ m → ∃ U, HasDerivAt U (B m x * L x) x := by
  dsimp only
  intro evenBase poleBase bare m hx
  let P (n : ℤ) := ∃ U, HasDerivAt U (weight PowerExtension.complex f g (-1/2 : ℂ) n x *
    logFactor PowerExtension.complex Complex.log a b c d f g p x) x
  refine lift_work_order (P := P) (x = 0) ?_ ?_ evenBase ?_ poleBase m hx
  · intro n hn hU
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare n (.inr (by omega))
    have ej : n-1+1 = n := by omega
    have ei : n-1-1 = n-2 := by omega
    have hd : (((n-1 : ℤ) : ℂ)+2*((-1/2 : ℂ)+1))*g ≠ 0 := by
      rw [show (((n-1 : ℤ) : ℂ)+2*((-1/2 : ℂ)+1))*g =
          g*((n : ℂ)+2*(-1/2 : ℂ)+1) by push_cast; ring]
      exact work_lower_denominator_ne_zero hg hn
    have h := rubiExtension03_04LowerXOrder_holds_complex a b c d f g p (-1/2 : ℂ) x
      (n-1) (by omega) hd hQ hD hW U V (by rwa [ei]) (by rwa [ej])
    exact ⟨_, by simpa only [ej] using h⟩
  · intro n hn hx hU
    obtain ⟨U, hU⟩ := hU
    obtain ⟨V, hV⟩ := bare (n+2) (.inl hx)
    have ej : n+1-1 = n := by omega
    have ei : n+1+1 = n+2 := by omega
    have hd : (((n+1 : ℤ) : ℂ))*f ≠ 0 := by
      rw [Int.cast_add, Int.cast_one]
      exact work_raise_denominator_ne_zero hf hn
    have h := rubiExtension03_04RaiseXOrder_holds_complex a b c d f g p (-1/2 : ℂ) x
      (n+1) (by omega) hx hd hQ hD hW U V (by rwa [ei]) (by rwa [ei])
    exact ⟨_, by simpa only [ej] using h⟩
  · have hd : g*((-1/2 : ℂ)+1) ≠ 0 := mul_ne_zero hg (by norm_num)
    exact ⟨_, rubiExtension03_04FirstXOrder_holds_complex a b c d f g p (-1/2 : ℂ) x hd hQ hD hW⟩

/-- The bare half-power weights use the same two-order steps. Only the even,
reciprocal, and first-order bare primitives are inputs. -/
theorem bare_work_monomial_covers_at_base {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I}
    (laws : PowerDerivativeLaws I P) {f g x : K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : P.powDefined (quadratic f g x) (-1/2)) :
    let B := weight P f g (-1/2)
    ∀ m : ℤ, (x ≠ 0 ∨ 0 ≤ m) →
      ((x ≠ 0 ∨ 0 ≤ workOrderBase m) → ∃ U, HasDerivAt U (B (workOrderBase m) x) x) →
      ∃ U, HasDerivAt U (B m x) x := by
  dsimp only
  intro m hx hbase
  let B := weight P f g (-1/2)
  refine lift_at_work_base (P := fun n => ∃ U, HasDerivAt U (B n x) x) (x = 0)
    ?_ ?_ m hx hbase
  · intro n hn hU
    obtain ⟨U, hU⟩ := hU
    have ej : n-1+1 = n := by omega
    have ei : n-1-1 = n-2 := by omega
    let j := n-1
    let A := ((j : K)+2*((-1/2 : K)+1))*g
    have hd : A ≠ 0 := by
      change (((n-1 : ℤ) : K)+2*((-1/2 : K)+1))*g ≠ 0
      rw [show (((n-1 : ℤ) : K)+2*((-1/2 : K)+1))*g = g*((n : K)+2*(-1/2)+1) by
        push_cast; ring]
      exact work_lower_denominator_ne_zero hg hn
    have h := bare_order_boundary (j := n-1) laws hQ (.inr (by omega))
    rw [ej,ei] at h
    refine ⟨_, ((h.sub (hU.const_mul ((j : K)*f))).div_const A).congr_deriv ?_⟩
    apply (div_eq_iff hd).2
    change A * B n x + (j : K)*f*B (n-2) x - (j : K)*f*B (n-2) x = B n x * A
    ring
  · intro n hn hx hU
    obtain ⟨U, hU⟩ := hU
    have ej : n+1-1 = n := by omega
    have ei : n+1+1 = n+2 := by omega
    let j := n+1
    let A := ((j : K)+2*((-1/2 : K)+1))*g
    let C := (j : K)*f
    have hd : C ≠ 0 := by
      change (((n+1 : ℤ) : K))*f ≠ 0
      rw [Int.cast_add, Int.cast_one]
      exact work_raise_denominator_ne_zero hf hn
    have h := bare_order_boundary (j := n+1) laws hQ (.inl hx)
    rw [ej,ei] at h
    refine ⟨_, ((h.sub (hU.const_mul A)).div_const C).congr_deriv ?_⟩
    apply (div_eq_iff hd).2
    change A * B (n+2) x + C*B n x - A*B (n+2) x = B n x * C
    ring

/-- Supplying all three bases closes the bare half-power weights. -/
theorem bare_work_monomial_covers {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I}
    (laws : PowerDerivativeLaws I P) {f g x : K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hQ : P.powDefined (quadratic f g x) (-1/2)) :
    let B := weight P f g (-1/2)
    (∃ U, HasDerivAt U (B 0 x) x) →
    (x ≠ 0 → ∃ U, HasDerivAt U (B (-1) x) x) →
    (∃ U, HasDerivAt U (B 1 x) x) →
    ∀ m : ℤ, x ≠ 0 ∨ 0 ≤ m → ∃ U, HasDerivAt U (B m x) x := by
  dsimp only
  intro evenBase poleBase oddBase m hx
  refine bare_work_monomial_covers_at_base laws hf hg hQ m hx ?_
  intro hx
  have hm : workOrderBase m = 0 ∨ workOrderBase m = 1 ∨ workOrderBase m = -1 := by
    unfold workOrderBase
    by_cases h₀ : m % 2 = 0 <;> by_cases h₁ : m < 0 <;> simp [h₀,h₁]
  rcases hm with hm | hm | hm
  · rw [hm]; exact evenBase
  · rw [hm]; exact oddBase
  · rw [hm] at hx ⊢
    exact poleBase (hx.resolve_right (by decide))

/-- Complex chart choices discharge both logarithmic base obligations.
The bare integrals still belong to the released rules. -/
theorem work_monomial_from_released_bare_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane) :
    let L := logFactor PowerExtension.complex Complex.log a b c d f g p
    let Q := quadratic f g
    (∀ n : ℤ, x ≠ 0 ∨ 0 ≤ n → ∃ V, HasDerivAt V (x^n / ComplexFunctions.sqrt (Q x)) x) →
    ∀ m : ℤ, x ≠ 0 ∨ 0 ≤ m →
      ∃ U, HasDerivAt U (x^m * L x / ComplexFunctions.sqrt (Q x)) x := by
  dsimp only
  intro bare m hx
  have weight_eq (n : ℤ) : weight PowerExtension.complex f g (-1/2) n x =
      x^n / ComplexFunctions.sqrt (quadratic f g x) := by
    change x^n * (quadratic f g x)^(-1/2 : ℂ) = _
    rw [show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    rfl
  have h := work_monomial_covers_complex a b c d f g p x hf hg (.inl hQ) hD hW
  simp only [weight_eq] at h
  obtain ⟨_, _, _, _, he⟩ := even_complex_chart_covers a b c d f g p x hf hg hQ hD hW
  have h₀ : ∃ U, HasDerivAt U (x^(0 : ℤ) / ComplexFunctions.sqrt (quadratic f g x) *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
    refine ⟨_, he.congr_deriv ?_⟩
    rw [zpow_zero]
    ring
  have h₁ (hx : x ≠ 0) : ∃ U, HasDerivAt U (x^(-1 : ℤ) / ComplexFunctions.sqrt (quadratic f g x) *
      logFactor PowerExtension.complex Complex.log a b c d f g p x) x := by
    obtain ⟨_, _, _, hp⟩ := reciprocal_complex_chart_covers a b c d f g p x hf hg hx hQ hD hW
    refine ⟨_, hp.congr_deriv ?_⟩
    rw [zpow_neg, zpow_one]
    ring
  obtain ⟨U, hU⟩ := h h₀ h₁ bare m hx
  exact ⟨U, hU.congr_deriv (by ring)⟩

/-- Local complex closure of the nondegenerate half-power lattice. This
chooses fixed analytic charts, not new Rubi dispatch predicates. -/
theorem work_half_power_covers_complex (a b c d f g p x : ℂ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hQ : quadratic f g x ∈ Complex.slitPlane)
    (hD : PowerExtension.complex.powDefined (d*quadratic f g x) p)
    (hW : logArgument PowerExtension.complex c d f g p x ∈ Complex.slitPlane)
    (m : ℤ) (hx : x ≠ 0 ∨ 0 ≤ m) :
    ∃ U, HasDerivAt U (x^m * logFactor PowerExtension.complex Complex.log a b c d f g p x /
      ComplexFunctions.sqrt (quadratic f g x)) x := by
  refine work_monomial_from_released_bare_complex a b c d f g p x hf hg hQ hD hW ?_ m hx
  have hd : PowerExtension.complex.powDefined (1*quadratic f g x) 0 :=
    .inl (by rwa [one_mul])
  have hw : logArgument PowerExtension.complex 1 1 f g 0 x ∈ Complex.slitPlane := by
    simp [logArgument, PowerExtension.complex]
  have eL : ∀ t, logFactor PowerExtension.complex Complex.log 1 0 1 1 f g 0 t = 1 := by
    intro t
    simp [logFactor]
  let B := weight PowerExtension.complex f g (-1/2)
  have weight_eq (n : ℤ) : B n x = x^n / ComplexFunctions.sqrt (quadratic f g x) := by
    change x^n * (quadratic f g x)^(-1/2 : ℂ) = _
    rw [show (-1/2 : ℂ) = -(2⁻¹) by ring, Complex.cpow_neg]
    rfl
  have h₀ : ∃ U, HasDerivAt U (B 0 x) x := by
    obtain ⟨_, _, _, _, he⟩ := even_complex_chart_covers 1 0 1 1 f g 0 x hf hg hQ hd hw
    refine ⟨_, he.congr_deriv ?_⟩
    dsimp only
    rw [weight_eq, zpow_zero, eL]
  have hp (hx : x ≠ 0) : ∃ U, HasDerivAt U (B (-1) x) x := by
    obtain ⟨_, _, _, he⟩ := reciprocal_complex_chart_covers 1 0 1 1 f g 0 x hf hg hx hQ hd hw
    refine ⟨_, he.congr_deriv ?_⟩
    dsimp only
    rw [weight_eq, zpow_neg, zpow_one, eL]
    ring
  have h₁ : ∃ U, HasDerivAt U (B 1 x) x := by
    have he := rubiExtension03_04FirstXOrder_holds_complex 1 0 1 1 f g 0 (-1/2) x
      (mul_ne_zero hg (by norm_num)) (.inl hQ) hd hw
    exact ⟨_, he.congr_deriv (by simp [eL,B])⟩
  intro n hn
  rw [← weight_eq]
  exact bare_work_monomial_covers PowerDerivativeLaws.complex hf hg (.inl hQ) h₀ hp h₁ n hn

end OSR.RubiExtension.Logarithms

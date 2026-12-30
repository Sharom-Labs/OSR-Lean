module

public import OSR.Heads.PolyLog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

/-! # Simple poles against a single logarithm

Use `z = (T-a)/(b-a)` for distinct poles after composing a chart `T` with the input variable.
The divided-by-`T-a` factor is kept in that variable. The constant in the kernel is an
arbitrary logarithm value at a reference point; no principal logarithms are split. -/

namespace OSR.RubiExtension.Logarithms

section Calculus
variable {K : Type} [NontriviallyNormedField K] {T L : K → K} {x τ a b : K}

private theorem pole_chart (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a) :
    let Z := fun t => (T t-a)/(b-a)
    Z x ≠ 0 ∧ HasDerivAt Z (Z x * (τ/(T x-a))) x := by
  dsimp only
  refine ⟨div_ne_zero (sub_ne_zero.mpr ha) (sub_ne_zero.mpr hab), ?_⟩
  apply ((hT.sub_const a).div_const (b-a)).congr_deriv
  field_simp [sub_ne_zero.mpr ha]

/-- A coincident letter gives the square of the normalized logarithm. -/
theorem coincident_pole {ell : K → K} [CharZero K]
    (hell : HasDerivAt ell (τ/(T x-a)) x) :
    HasDerivAt (fun t => (ell t)^2/2) (ell x * τ/(T x-a)) x := by
  apply ((hell.pow 2).div_const 2).congr_deriv
  ring

/-- One parts step for a higher-order pole or a polynomial term. `V` is the rational
primitive of the corresponding weight; the residual is rational. -/
theorem rational_parts (V U : K → K) {R l : K}
    (hV : HasDerivAt V R x) (hL : HasDerivAt L l x)
    (hU : HasDerivAt U (V x*l) x) :
    HasDerivAt (fun t => V t*L t-U t) (R*L x) x := by
  exact ((hV.mul hL).sub hU).congr_deriv (by ring)

end Calculus

/-- Distinct letters, direct complex chart. Subtract `gamma = Log(1-Z(x₀))` times
`ell` for the normalized log at `x₀`. -/
theorem distinct_pole_holds_complex {T ell : ℂ → ℂ} {x τ a b gamma : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hell : HasDerivAt ell (τ/(T x-a)) x) :
    let Z := fun t => (T t-a)/(b-a)
    Z x ∈ Heads.polyLogPlane →
    HasDerivAt (fun t => -Heads.complexPolyLog 2 (Z t)-gamma*ell t)
      ((Complex.log (1-Z x)-gamma)*τ/(T x-a)) x := by
  dsimp only
  intro hz
  obtain ⟨h0,hZ⟩ := pole_chart hT hab ha
  have h := (Heads.hasDerivAt_complexPolyLog 2 hz h0).comp x hZ
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hz] at h
  apply (h.neg.sub (hell.const_mul gamma)).congr_deriv
  field_simp

/-- Distinct letters, reciprocal complex chart. The sum of two logarithms is left
unsplit, including in the reference value `gamma`. -/
theorem distinct_pole_reciprocal_holds_complex {T ell : ℂ → ℂ} {x τ a b gamma : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hell : HasDerivAt ell (τ/(T x-a)) x) :
    let Z := fun t => (T t-a)/(b-a)
    (Z x)⁻¹ ∈ Heads.polyLogPlane → Z x ∈ Complex.slitPlane →
    HasDerivAt (fun t => Heads.complexPolyLog 2 ((Z t)⁻¹) + (Complex.log (Z t))^2/2 - gamma*ell t)
      ((Complex.log (1-(Z x)⁻¹)+Complex.log (Z x)-gamma)*τ/(T x-a)) x := by
  dsimp only
  intro hz hlog
  obtain ⟨h0,hZ⟩ := pole_chart hT hab ha
  have hi := hZ.inv h0
  have h := (Heads.hasDerivAt_complexPolyLog 2 hz (inv_ne_zero h0)).comp x hi
  rw [show (2:ℂ)-1=1 by norm_num, Heads.complexPolyLog_one hz] at h
  have hl := (Complex.hasDerivAt_log hlog).comp x hZ
  apply ((h.add ((hl.pow 2).div_const 2)).sub (hell.const_mul gamma)).congr_deriv
  simp only [Function.comp_apply, Pi.neg_apply]
  field_simp
  ring

/-- Direct real chart for two real letters. Here `Log(1-Z)` is already real. -/
theorem distinct_pole_holds_real {T ell : ℝ → ℝ} {x τ a b gamma : ℝ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hell : HasDerivAt ell (τ/(T x-a)) x) :
    let Z := fun t => (T t-a)/(b-a)
    Z x < 1 →
    HasDerivAt (fun t => -Heads.realPolyLog 2 (Z t)-gamma*ell t)
      ((Real.log (1-Z x)-gamma)*τ/(T x-a)) x := by
  dsimp only
  intro hz
  obtain ⟨h0,hZ⟩ := pole_chart hT hab ha
  have h := (Heads.hasDerivAt_realPolyLog 2 hz h0).comp x hZ
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one hz] at h
  apply (h.neg.sub (hell.const_mul gamma)).congr_deriv
  field_simp

/-- Real reciprocal chart, using `Log(Abs(Z))` on the positive `Z > 1` side. -/
theorem distinct_pole_reciprocal_holds_real {T ell : ℝ → ℝ} {x τ a b gamma : ℝ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hell : HasDerivAt ell (τ/(T x-a)) x) :
    let Z := fun t => (T t-a)/(b-a)
    1 < Z x →
    HasDerivAt (fun t => Heads.realPolyLog 2 ((Z t)⁻¹) + (Real.log |Z t|)^2/2 - gamma*ell t)
      ((Real.log (1-(Z x)⁻¹)+Real.log |Z x|-gamma)*τ/(T x-a)) x := by
  dsimp only
  intro hz
  obtain ⟨h0,hZ⟩ := pole_chart hT hab ha
  have h1 := inv_lt_one_of_one_lt₀ hz
  have h := (Heads.hasDerivAt_realPolyLog 2 h1 (inv_ne_zero h0)).comp x (hZ.inv h0)
  rw [show (2:ℝ)-1=1 by norm_num, Heads.realPolyLog_one h1] at h
  have hl := (Real.hasDerivAt_log h0).comp x hZ
  simp only [Real.log_abs]
  apply ((h.add ((hl.pow 2).div_const 2)).sub (hell.const_mul gamma)).congr_deriv
  simp only [Function.comp_apply, Pi.neg_apply]
  field_simp
  ring

section Closure

variable {K : Type} [NontriviallyNormedField K] {T L E B G : K → K} {x τ a b β : K}

/-- Preserve the written logarithm. The difference `L-βB` is locally constant,
so it can be multiplied by the bare primitive `E` without choosing a reference
value in the result. -/
theorem simple_pole_correction
    (hL : HasDerivAt L (β*τ/(T x-b)) x)
    (hB : HasDerivAt B (τ/(T x-b)) x)
    (hE : HasDerivAt E (τ/(T x-a)) x)
    (hG : HasDerivAt G (B x*τ/(T x-a)) x) :
    HasDerivAt (fun t => (L t-β*B t)*E t+β*G t) (L x*τ/(T x-a)) x := by
  have h := (((hL.sub (hB.const_mul β)).mul hE).add (hG.const_mul β))
  exact h.congr_deriv (by simp only [Pi.sub_apply]; ring)

end Closure

/-- Affine, distinct real letters with a direct dilogarithm argument. -/
theorem real_simple_pole_log_holds_real {T L : ℝ → ℝ} {x τ a b β : ℝ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hL : HasDerivAt L (β*τ/(T x-b)) x) :
    let Z := fun t => (T t-a)/(b-a)
    Z x < 1 →
    HasDerivAt (fun t => (L t-β*Real.log (1-Z t))*Real.log |T t-a| -
      β*Heads.realPolyLog 2 (Z t)) (L x*τ/(T x-a)) x := by
  dsimp only
  intro hz
  let Z := fun t => (T t-a)/(b-a)
  let E := fun t => Real.log |T t-a|
  change Z x < 1 at hz
  have h1 : 0 < 1-Z x := sub_pos.2 hz
  have e : 1-Z x = (b-T x)/(b-a) := by dsimp [Z]; field_simp; ring
  have hb : T x-b ≠ 0 := by
    intro h
    have hh := sub_eq_zero.1 h
    rw [e, hh, sub_self, zero_div] at h1
    exact (lt_irrefl _ h1)
  have hE : HasDerivAt E (τ/(T x-a)) x := by
    have h := (Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x (hT.sub_const a)
    have h' := h.congr_deriv (show (T x-a)⁻¹*τ = τ/(T x-a) by ring)
    refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => ?_))
    exact Real.log_abs _
  have hB : HasDerivAt (fun t => Real.log (1-Z t)) (τ/(T x-b)) x := by
    have hZ := (hT.sub_const a).div_const (b-a)
    apply ((Real.hasDerivAt_log h1.ne').comp x (hZ.neg.const_add 1)).congr_deriv
    change (1-Z x)⁻¹ * -(τ/(b-a)) = _
    rw [e, show b-T x = -(T x-b) by ring]; field_simp
  have hG := distinct_pole_holds_real (gamma := 0) hT hab ha hE hz
  have hG' : HasDerivAt (fun t => -Heads.realPolyLog 2 (Z t))
        (Real.log (1-Z x)*τ/(T x-a)) x := by
    simpa only [zero_mul, sub_zero] using hG
  simpa only [mul_neg, ← sub_eq_add_neg] using simple_pole_correction hL hB hE hG'

/-- Affine, distinct complex letters with a direct dilogarithm argument. The
logarithm of `T-a` can use any nonzero chart scale `σ`. -/
theorem complex_simple_pole_log_holds_complex {T L : ℂ → ℂ} {x τ a b β σ : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (hEarg : σ*(T x-a) ∈ Complex.slitPlane)
    (hL : HasDerivAt L (β*τ/(T x-b)) x) :
    let Z := fun t => (T t-a)/(b-a)
    Z x ∈ Heads.polyLogPlane →
    HasDerivAt (fun t => (L t-β*Complex.log (1-Z t))*Complex.log (σ*(T t-a)) -
      β*Heads.complexPolyLog 2 (Z t)) (L x*τ/(T x-a)) x := by
  dsimp only
  intro hz
  let Z := fun t => (T t-a)/(b-a)
  let E := fun t => Complex.log (σ*(T t-a))
  change Z x ∈ Heads.polyLogPlane at hz
  have h1 : 1-Z x ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by simp; linarith)
  have e : 1-Z x = (b-T x)/(b-a) := by dsimp [Z]; field_simp; ring
  have hb : T x-b ≠ 0 := by
    intro h
    have hh := sub_eq_zero.1 h
    have hz0 := Complex.slitPlane_ne_zero h1
    rw [e, hh, sub_self, zero_div] at hz0
    exact hz0 rfl
  obtain ⟨hσ,ha⟩ := mul_ne_zero_iff.1 (Complex.slitPlane_ne_zero hEarg)
  have hE : HasDerivAt E (τ/(T x-a)) x := by
    have h := (Complex.hasDerivAt_log hEarg).comp x ((hT.sub_const a).const_mul σ)
    exact h.congr_deriv (by field_simp)
  have hB : HasDerivAt (fun t => Complex.log (1-Z t)) (τ/(T x-b)) x := by
    have hZ := (hT.sub_const a).div_const (b-a)
    apply ((Complex.hasDerivAt_log h1).comp x (hZ.neg.const_add 1)).congr_deriv
    change (1-Z x)⁻¹ * -(τ/(b-a)) = _
    rw [e, show b-T x = -(T x-b) by ring]; field_simp
  have hG := distinct_pole_holds_complex (gamma := 0) hT hab (sub_ne_zero.1 ha) hE hz
  have hG' : HasDerivAt (fun t => -Heads.complexPolyLog 2 (Z t))
        (Complex.log (1-Z x)*τ/(T x-a)) x := by
    simpa only [zero_mul, sub_zero] using hG
  simpa only [mul_neg, ← sub_eq_add_neg] using simple_pole_correction hL hB hE hG'

/-- The reciprocal logarithms have the same derivative as the direct chart's
logarithm, even at a point on its cut. -/
theorem reciprocal_log_slope {K : Type} [NontriviallyNormedField K] {log : K → K}
    {T : K → K} {x τ a b : K} (hT : HasDerivAt T τ x)
    (hab : b ≠ a) (ha : T x ≠ a) (hb : T x ≠ b) :
    let Z := fun t => (T t-a)/(b-a)
    HasDerivAt log (1-(Z x)⁻¹)⁻¹ (1-(Z x)⁻¹) →
    HasDerivAt log (Z x)⁻¹ (Z x) →
    HasDerivAt (fun t => log (1-(Z t)⁻¹) + log (Z t)) (τ/(T x-b)) x := by
  dsimp only
  intro h1 h2
  obtain ⟨h0,hZ⟩ := pole_chart hT hab ha
  rw [sub_eq_add_neg] at h1
  have d1 := h1.comp x ((hZ.inv h0).neg.const_add (1 : K))
  have d2 := h2.comp x hZ
  have ef (t : K) : log (1-((T t-a)/(b-a))⁻¹) = log (1 + -((T t-a)/(b-a))⁻¹) := by rw [sub_eq_add_neg]
  simp only [ef]
  apply (d1.add d2).congr_deriv
  have he : 1-((T x-a)/(b-a))⁻¹ = (T x-b)/(T x-a) := by
    rw [inv_div]; field_simp [sub_ne_zero.2 ha]; ring
  rw [show 1 + -((T x-a)/(b-a))⁻¹ = (T x-b)/(T x-a) by rwa [← sub_eq_add_neg]]
  field_simp [sub_ne_zero.2 ha, sub_ne_zero.2 hab, sub_ne_zero.2 hb]
  ring

/-- Affine, distinct real letters on the other side of the direct `PolyLog` slit. -/
theorem real_simple_pole_reciprocal_holds_real {T L : ℝ → ℝ} {x τ a b β : ℝ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a)
    (hL : HasDerivAt L (β*τ/(T x-b)) x) :
    let Z := fun t => (T t-a)/(b-a)
    1 < Z x →
    HasDerivAt (fun t => (L t-β*(Real.log (1-(Z t)⁻¹)+Real.log |Z t|))*Real.log |T t-a| +
      β*(Heads.realPolyLog 2 ((Z t)⁻¹)+(Real.log |Z t|)^2/2)) (L x*τ/(T x-a)) x := by
  dsimp only
  intro hz
  let Z := fun t => (T t-a)/(b-a)
  let E := fun t => Real.log |T t-a|
  change 1 < Z x at hz
  have h0 := (zero_lt_one.trans hz).ne'
  have h1 : 0 < 1-(Z x)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hz)
  have hb : T x ≠ b := by
    intro he
    have e1 : Z x = 1 := by dsimp [Z]; rw [he, div_self (sub_ne_zero.2 hab)]
    exact lt_irrefl _ (e1 ▸ hz)
  have hE : HasDerivAt E (τ/(T x-a)) x := by
    have hd := (Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x (hT.sub_const a)
    refine (hd.congr_deriv (show (T x-a)⁻¹*τ = τ/(T x-a) by ring)).congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall (fun t => Real.log_abs _)
  have hB := reciprocal_log_slope hT hab ha hb (Real.hasDerivAt_log h1.ne') (Real.hasDerivAt_log h0)
  have hG := distinct_pole_reciprocal_holds_real (gamma := 0) hT hab ha hE hz
  rw [show (fun t => Heads.realPolyLog 2 ((Z t)⁻¹)+(Real.log |Z t|)^2/2-0*E t) =
       (fun t => Heads.realPolyLog 2 ((Z t)⁻¹)+(Real.log |Z t|)^2/2) by funext; simp] at hG
  simp only [E, sub_zero, Real.log_abs] at hG hE ⊢
  exact simple_pole_correction hL hB hE hG

/-- Affine, distinct complex letters on the reciprocal dilogarithm chart. -/
theorem complex_simple_pole_reciprocal_holds_complex {T L : ℂ → ℂ} {x τ a b β σ : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (hEarg : σ*(T x-a) ∈ Complex.slitPlane)
    (hL : HasDerivAt L (β*τ/(T x-b)) x) :
    let Z := fun t => (T t-a)/(b-a)
    (Z x)⁻¹ ∈ Heads.polyLogPlane → Z x ∈ Complex.slitPlane →
    HasDerivAt (fun t => (L t-β*(Complex.log (1-(Z t)⁻¹)+Complex.log (Z t)))*
      Complex.log (σ*(T t-a)) + β*(Heads.complexPolyLog 2 ((Z t)⁻¹)+(Complex.log (Z t))^2/2))
      (L x*τ/(T x-a)) x := by
  dsimp only
  intro hz h0
  let Z := fun t => (T t-a)/(b-a)
  let E := fun t => Complex.log (σ*(T t-a))
  change (Z x)⁻¹ ∈ Heads.polyLogPlane at hz
  change Z x ∈ Complex.slitPlane at h0
  have h1 : 1-(Z x)⁻¹ ∈ Complex.slitPlane := by
    rcases hz with h | h
    · exact .inr (by simpa using h)
    · exact .inl (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.2 h)
  obtain ⟨hσ,ha⟩ := mul_ne_zero_iff.1 (Complex.slitPlane_ne_zero hEarg)
  have hb : T x ≠ b := by
    intro he
    have e1 : Z x = 1 := by dsimp [Z]; rw [he, div_self (sub_ne_zero.2 hab)]
    have hh := Complex.slitPlane_ne_zero h1
    rw [e1, inv_one, sub_self] at hh
    exact hh rfl
  have hE : HasDerivAt E (τ/(T x-a)) x := by
    have h := (Complex.hasDerivAt_log hEarg).comp x ((hT.sub_const a).const_mul σ)
    exact h.congr_deriv (by field_simp)
  have hB := reciprocal_log_slope hT hab (sub_ne_zero.1 ha) hb (Complex.hasDerivAt_log h1) (Complex.hasDerivAt_log h0)
  have hG := distinct_pole_reciprocal_holds_complex (gamma := 0) hT hab (sub_ne_zero.1 ha) hE hz h0
  simp only [zero_mul, sub_zero] at hG
  exact simple_pole_correction hL hB hE hG

end OSR.RubiExtension.Logarithms

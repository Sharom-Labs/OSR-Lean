module

public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure
import OSR.Toolkit.UniqueSquareRoots
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section

/-! # Square-root selection of the complex pole charts -/

namespace OSR.RubiExtension.Logarithms

open Filter Topology

private theorem inv_re_lt_one {z : ℂ} (h : 1 < z.re) : (z⁻¹).re < 1 := by
  have hz : 0 < z.re := zero_lt_one.trans h
  rw [Complex.inv_re, div_lt_iff₀ (Complex.normSq_pos.2 (by intro e; simp [e] at hz))]
  rw [Complex.normSq_apply, one_mul]
  nlinarith [sq_nonneg z.im, mul_pos (sub_pos.2 h) hz]

private theorem fold_left {z : ℂ} (h : z.re < 1) : ComplexFunctions.sqrt ((1-z)^2) = 1-z :=
  OSR.Toolkit.complex_sqrt_unique (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.2 h) rfl

private theorem fold_right {z : ℂ} (h : 1 < z.re) : ComplexFunctions.sqrt ((1-z)^2) = z-1 :=
  OSR.Toolkit.complex_sqrt_unique (by rw [Complex.sub_re, Complex.one_re]; exact sub_pos.2 h) (by ring)

/-- The written square root selects one of the two proven complex charts without
computing partial fractions or making a symbolic test on the running variable. -/
theorem folded_complex_simple_pole_log {T L : ℂ → ℂ} {x τ a b β σ : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (hE : σ*(T x-a) ∈ Complex.slitPlane)
    (hL : HasDerivAt L (β*τ/(T x-b)) x) :
    let Z := fun t => (T t-a)/(b-a)
    let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let E := fun t => Complex.log (σ*(T t-a))
    let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
      (Complex.log (M t))^2/2
    (Z x).re ≠ 1 →
    HasDerivAt (fun t => (L t-β*B t)*E t+β*G t) (L x*τ/(T x-a)) x := by
  dsimp only
  let Z := fun t => (T t-a)/(b-a)
  let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
  let M := fun t => (1+Z t+S t)/2
  let E := fun t => Complex.log (σ*(T t-a))
  let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
  let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
    (Complex.log (M t))^2/2
  change (Z x).re ≠ 1 → HasDerivAt (fun t => (L t-β*B t)*E t+β*G t) (L x*τ/(T x-a)) x
  intro hz
  have dZ := (hT.sub_const a).div_const (b-a)
  have hc : ContinuousAt (fun t => (Z t).re) x := Complex.continuous_re.continuousAt.comp dZ.continuousAt
  rcases hz.lt_or_gt with hz | hz
  · have hd := complex_simple_pole_log_holds_complex hT hab hE hL (.inr hz)
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc (Iio_mem_nhds hz)] with t ht
    change (Z t).re < 1 at ht
    have es : S t = 1-Z t := fold_left ht
    have em : M t = 1 := by dsimp only [M]; rw [es]; ring
    have h0 : 1-Z t ≠ 0 := by intro he; have h := congrArg Complex.re he; rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h; linarith
    change (L t-β*B t)*E t+β*G t = (L t-β*Complex.log (1-Z t))*E t-β*Heads.complexPolyLog 2 (Z t)
    dsimp only [B,G]
    rw [em, es, neg_div, div_self h0]
    simp [sub_eq_add_neg]
  · have hd := complex_simple_pole_reciprocal_holds_complex hT hab hE hL (.inr (inv_re_lt_one hz))
      (.inl (zero_lt_one.trans hz))
    apply hd.congr_of_eventuallyEq
    filter_upwards [hc (Ioi_mem_nhds hz)] with t ht
    change 1 < (Z t).re at ht
    have es : S t = Z t-1 := fold_right ht
    have em : M t = Z t := by dsimp only [M]; rw [es]; ring
    have h0 : Z t-1 ≠ 0 := by intro he; have h := congrArg Complex.re he; rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h; linarith
    have hZ0 : Z t ≠ 0 := by intro he; rw [he, Complex.zero_re] at ht; linarith
    change (L t-β*B t)*E t+β*G t =
      (L t-β*(Complex.log (1-(Z t)⁻¹)+Complex.log (Z t)))*E t +
        β*(Heads.complexPolyLog 2 ((Z t)⁻¹)+(Complex.log (Z t))^2/2)
    dsimp only [B,G]
    rw [em, es, show -(1-Z t) = Z t-1 by ring, div_self h0,
      show Z t/(Z t)^2 = (Z t)⁻¹ by field_simp, one_mul]

/-- Complex derivative of the same folded pair, before it is combined with the
source log. The bare logarithm chart is arbitrary here. -/
theorem folded_complex_pole_pair {T : ℂ → ℂ} {x τ a b : ℂ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a) (hb : T x ≠ b) :
    let Z := fun t => (T t-a)/(b-a)
    let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
    let M := fun t => (1+Z t+S t)/2
    let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
    let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
      (Complex.log (M t))^2/2
    (Z x).re ≠ 1 → HasDerivAt B (τ/(T x-b)) x ∧ HasDerivAt G (B x*τ/(T x-a)) x := by
  dsimp only
  let Z := fun t => (T t-a)/(b-a)
  let S := fun t => ComplexFunctions.sqrt ((1-Z t)^2)
  let M := fun t => (1+Z t+S t)/2
  let B := fun t => Complex.log (1-Z t/(M t)^2)+Complex.log (M t)
  let G := fun t => -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+
    (Complex.log (M t))^2/2
  change (Z x).re ≠ 1 → HasDerivAt B (τ/(T x-b)) x ∧ HasDerivAt G (B x*τ/(T x-a)) x
  intro hz
  have dZ := (hT.sub_const a).div_const (b-a)
  have hc : ContinuousAt (fun t => (Z t).re) x := Complex.continuous_re.continuousAt.comp dZ.continuousAt
  let E := fun t => Complex.log ((T t-a)/(T x-a))
  have hE : HasDerivAt E (τ/(T x-a)) x := by
    have he : (T x-a)/(T x-a) ∈ Complex.slitPlane := by rw [div_self (sub_ne_zero.2 ha)]; simp
    apply ((Complex.hasDerivAt_log he).comp x ((hT.sub_const a).div_const (T x-a))).congr_deriv
    rw [div_self (sub_ne_zero.2 ha), inv_one, one_mul]
  rcases hz.lt_or_gt with hz | hz
  · have hnt : ∀ᶠ t in 𝓝 x, (Z t).re < 1 := hc (Iio_mem_nhds hz)
    have em : ∀ᶠ t in 𝓝 x, M t = 1 := hnt.mono fun t ht => by
      dsimp only [M,S]; rw [fold_left ht]; ring
    have eB : B =ᶠ[𝓝 x] fun t => Complex.log (1-Z t) := em.mono fun t ht => by
      change Complex.log (1-Z t/(M t)^2)+Complex.log (M t) = _
      simp [ht]
    have eG : G =ᶠ[𝓝 x] fun t => -Heads.complexPolyLog 2 (Z t) := by
      filter_upwards [em,hnt] with t hm ht
      have h0 : 1-Z t ≠ 0 := by
        intro he; have h := congrArg Complex.re he
        rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h; linarith
      change -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+(Complex.log (M t))^2/2 = _
      rw [hm, show S t = 1-Z t from fold_left ht, neg_div, div_self h0]
      simp
    have hcut : 1-Z x ∈ Complex.slitPlane := .inl (by rw [Complex.sub_re, Complex.one_re]; linarith)
    have hB : HasDerivAt (fun t => Complex.log (1-Z t)) (τ/(T x-b)) x := by
      apply ((Complex.hasDerivAt_log hcut).comp x (dZ.neg.const_add 1)).congr_deriv
      change (1-Z x)⁻¹ * -(τ/(b-a)) = _
      rw [show 1-Z x = (b-T x)/(b-a) by dsimp [Z]; field_simp; ring,
        show b-T x = -(T x-b) by ring]
      field_simp
    have hG := distinct_pole_holds_complex (gamma := 0) hT hab ha hE (.inr hz)
    simp only [zero_mul, sub_zero] at hG
    exact ⟨hB.congr_of_eventuallyEq eB, (hG.congr_deriv (by rw [eB.self_of_nhds])).congr_of_eventuallyEq eG⟩
  · have hnt : ∀ᶠ t in 𝓝 x, 1 < (Z t).re := hc (Ioi_mem_nhds hz)
    have em : ∀ᶠ t in 𝓝 x, M t = Z t := hnt.mono fun t ht => by
      dsimp only [M,S]; rw [fold_right ht]; ring
    have eB : B =ᶠ[𝓝 x] fun t => Complex.log (1-(Z t)⁻¹)+Complex.log (Z t) := by
      filter_upwards [em,hnt] with t hm ht
      have h0 : Z t ≠ 0 := by intro he; rw [he, Complex.zero_re] at ht; linarith
      change Complex.log (1-Z t/(M t)^2)+Complex.log (M t) = _
      rw [hm, show Z t/(Z t)^2 = (Z t)⁻¹ by field_simp]
    have eG : G =ᶠ[𝓝 x] fun t => Heads.complexPolyLog 2 ((Z t)⁻¹)+(Complex.log (Z t))^2/2 := by
      filter_upwards [em,hnt] with t hm ht
      have h0 : Z t ≠ 0 := by intro he; rw [he, Complex.zero_re] at ht; linarith
      have h1 : Z t-1 ≠ 0 := by
        intro he; have h := congrArg Complex.re he
        rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at h; linarith
      change -(1-Z t)/S t * Heads.complexPolyLog 2 (Z t/(M t)^2)+(Complex.log (M t))^2/2 = _
      rw [hm, show S t = Z t-1 from fold_right ht, show -(1-Z t) = Z t-1 by ring, div_self h1,
        show Z t/(Z t)^2 = (Z t)⁻¹ by field_simp, one_mul]
    have hcut₁ : Z x ∈ Complex.slitPlane := .inl (zero_lt_one.trans hz)
    have hcut₂ : 1-(Z x)⁻¹ ∈ Complex.slitPlane := .inl (by
      rw [Complex.sub_re, Complex.one_re]; exact sub_pos.2 (inv_re_lt_one hz))
    have hB := reciprocal_log_slope hT hab ha hb (Complex.hasDerivAt_log hcut₂) (Complex.hasDerivAt_log hcut₁)
    have hG := distinct_pole_reciprocal_holds_complex (gamma := 0) hT hab ha hE (.inr (inv_re_lt_one hz)) hcut₁
    simp only [zero_mul, sub_zero] at hG
    exact ⟨hB.congr_of_eventuallyEq eB, (hG.congr_deriv (by rw [eB.self_of_nhds])).congr_of_eventuallyEq eG⟩

end OSR.RubiExtension.Logarithms

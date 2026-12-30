module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure

@[expose] public noncomputable section

/-! # Real dilogarithm charts with real letters

The affine arguments may lie on either side of 1. The absolute value in
`M` selects the real chart in the result itself, not in a test on symbolic `x`. -/

namespace OSR.RubiExtension.Logarithms

open Filter Topology

private theorem folded_dilog_argument_of_lt {u : ℝ} (h : u < 1) :
    (1+u+|1-u|)/2 = 1 := by rw [abs_of_pos (sub_pos.2 h)]; ring

private theorem folded_dilog_argument_of_gt {u : ℝ} (h : 1 < u) :
    (1+u+|1-u|)/2 = u := by rw [abs_of_neg (sub_neg.2 h)]; ring

/-- Each real pole pair is expressed with real `PolyLog` arguments below 1.
All functions take the original integration variable. -/
theorem folded_real_pole_pair {T : ℝ → ℝ} {a b x τ : ℝ}
    (hT : HasDerivAt T τ x) (hab : b ≠ a) (ha : T x ≠ a) (hb : T x ≠ b) :
    let Z := fun t => (T t-a)/(b-a)
    let M := fun t => (1+Z t+|1-Z t|)/2
    let B := fun t => Real.log (1-Z t/(M t)^2)+Real.log (M t)
    let G := fun t => -(1-Z t)/|1-Z t| * Heads.realPolyLog 2 (Z t/(M t)^2)+
      (Real.log (M t))^2/2
    HasDerivAt B (τ/(T x-b)) x ∧ HasDerivAt G (B x*τ/(T x-a)) x := by
  dsimp only
  let Z := fun t => (T t-a)/(b-a)
  let M := fun t => (1+Z t+|1-Z t|)/2
  let B := fun t => Real.log (1-Z t/(M t)^2)+Real.log (M t)
  let G := fun t => -(1-Z t)/|1-Z t| * Heads.realPolyLog 2 (Z t/(M t)^2)+
    (Real.log (M t))^2/2
  change HasDerivAt B (τ/(T x-b)) x ∧ HasDerivAt G (B x*τ/(T x-a)) x
  have dZ := (hT.sub_const a).div_const (b-a)
  have hz : Z x ≠ 1 := by
    intro he; apply hb; dsimp [Z] at he
    have h := (div_eq_iff (sub_ne_zero.2 hab)).1 he
    linarith
  have hz0 : Z x ≠ 0 := div_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hab)
  let E := fun t => Real.log (T t-a)
  have dE : HasDerivAt E (τ/(T x-a)) x := by
    exact ((Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x (hT.sub_const a)).congr_deriv (show (T x-a)⁻¹*τ = τ/(T x-a) by ring)
  rcases hz.lt_or_gt with hz | hz
  · have hnt : ∀ᶠ t in 𝓝 x, Z t < 1 := dZ.continuousAt (Iio_mem_nhds hz)
    have eB : B =ᶠ[𝓝 x] fun t => Real.log (1-Z t) := hnt.mono fun t ht => by
      change Real.log (1-Z t/(M t)^2)+Real.log (M t) = _
      simp [M, folded_dilog_argument_of_lt ht]
    have eG : G =ᶠ[𝓝 x] fun t => -Heads.realPolyLog 2 (Z t) := hnt.mono fun t ht => by
      change -(1-Z t)/|1-Z t| * Heads.realPolyLog 2 (Z t/(M t)^2)+(Real.log (M t))^2/2 = _
      rw [abs_of_pos (sub_pos.2 ht), neg_div, div_self (sub_pos.2 ht).ne']
      simp [M, folded_dilog_argument_of_lt ht]
    have hb' : HasDerivAt (fun t => Real.log (1-Z t)) (τ/(T x-b)) x := by
      apply ((Real.hasDerivAt_log (sub_pos.2 hz).ne').comp x (dZ.neg.const_add 1)).congr_deriv
      change (1-Z x)⁻¹ * -(τ/(b-a)) = _
      rw [show 1-Z x = (b-T x)/(b-a) by dsimp [Z]; field_simp; ring]
      have hh : b-T x ≠ 0 := sub_ne_zero.2 (Ne.symm hb)
      field_simp [hh, sub_ne_zero.2 hb]; ring
    have hg := distinct_pole_holds_real (gamma := 0) hT hab ha dE hz
    simp only [zero_mul, sub_zero] at hg
    refine ⟨hb'.congr_of_eventuallyEq eB, ?_⟩
    exact (hg.congr_deriv (by rw [eB.self_of_nhds])).congr_of_eventuallyEq eG
  · have hnt : ∀ᶠ t in 𝓝 x, 1 < Z t := dZ.continuousAt (Ioi_mem_nhds hz)
    have eB : B =ᶠ[𝓝 x] fun t => Real.log (1-(Z t)⁻¹)+Real.log (Z t) := hnt.mono fun t ht => by
      change Real.log (1-Z t/(M t)^2)+Real.log (M t) = _
      simp only [M, folded_dilog_argument_of_gt ht]
      rw [show Z t/(Z t)^2 = (Z t)⁻¹ by field_simp [(zero_lt_one.trans ht).ne']]
    have eG : G =ᶠ[𝓝 x] fun t => Heads.realPolyLog 2 ((Z t)⁻¹)+(Real.log (Z t))^2/2 :=
      hnt.mono fun t ht => by
        change -(1-Z t)/|1-Z t| * Heads.realPolyLog 2 (Z t/(M t)^2)+(Real.log (M t))^2/2 = _
        rw [abs_of_neg (sub_neg.2 ht), div_self (neg_ne_zero.2 (sub_neg.2 ht).ne)]
        simp only [one_mul, M, folded_dilog_argument_of_gt ht]
        rw [show Z t/(Z t)^2 = (Z t)⁻¹ by field_simp [(zero_lt_one.trans ht).ne']]
    have hd1 := (Real.hasDerivAt_log (sub_pos.2 (inv_lt_one_of_one_lt₀ hz)).ne').comp x
      ((dZ.inv hz0).neg.const_add 1)
    have hd2 := (Real.hasDerivAt_log hz0).comp x dZ
    have hb' : HasDerivAt (fun t => Real.log (1-(Z t)⁻¹)+Real.log (Z t)) (τ/(T x-b)) x := by
      apply (hd1.add hd2).congr_deriv
      change (1-(Z x)⁻¹)⁻¹ * -(-(τ/(b-a))/(Z x)^2)+(Z x)⁻¹*(τ/(b-a)) = _
      have eh : 1-(Z x)⁻¹ = (T x-b)/(T x-a) := by
        dsimp [Z]; rw [inv_div]; field_simp [sub_ne_zero.2 ha]; ring
      rw [eh]; dsimp [Z]; field_simp [sub_ne_zero.2 ha, sub_ne_zero.2 hab, sub_ne_zero.2 hb]; ring
    have hg := distinct_pole_reciprocal_holds_real (gamma := 0) hT hab ha dE hz
    simp only [zero_mul, sub_zero, Real.log_abs] at hg
    refine ⟨hb'.congr_of_eventuallyEq eB, ?_⟩
    apply (hg.congr_deriv (by rw [eB.self_of_nhds])).congr_of_eventuallyEq eG

open OSR.FractionalPower

/-- A simple pole at `a` distinct from both real roots of the log's quadratic.
The constant phase is carried by `L`; the root letters determine only its slope. -/
theorem real_quadratic_log_simple_pole
    (A b c f g p a r x : ℝ) (hg : g ≠ 0) (hf : f = g*r*(-r))
    (ha : x ≠ a) (hr₁ : r ≠ a) (hr₂ : -r ≠ a)
    (hD : PowerExtension.real.powDefined (quadratic f g x) p)
    (hW : 0 < logArgument PowerExtension.real c 1 f g p x) :
    let L := logFactor PowerExtension.real Real.log A b c 1 f g p
    let Z := fun R t => (t-a)/(R-a)
    let M := fun R t => (1+Z R t+|1-Z R t|)/2
    let B := fun R t => Real.log (1-Z R t/(M R t)^2)+Real.log (M R t)
    let G := fun R t => -(1-Z R t)/|1-Z R t| * Heads.realPolyLog 2 (Z R t/(M R t)^2)+
      (Real.log (M R t))^2/2
    HasDerivAt (fun t => (L t-b*p*(B r t+B (-r) t))*Real.log |t-a| + b*p*(G r t+G (-r) t))
      (L x/(x-a)) x := by
  dsimp only
  let L := logFactor PowerExtension.real Real.log A b c 1 f g p
  let Z := fun R t => (t-a)/(R-a)
  let M := fun R t => (1+Z R t+|1-Z R t|)/2
  let B := fun R t => Real.log (1-Z R t/(M R t)^2)+Real.log (M R t)
  let G := fun R t => -(1-Z R t)/|1-Z R t| * Heads.realPolyLog 2 (Z R t/(M R t)^2)+
    (Real.log (M R t))^2/2
  let E := fun t => Real.log |t-a|
  have hq : quadratic f g x ≠ 0 := PowerDerivativeLaws.real.ne_zero _ _ hD
  have hfact : quadratic f g x = g*(x-r)*(x+r) := by rw [quadratic, hf]; ring
  have hroot₁ : x ≠ r := by
    intro he; apply hq; rw [hfact, he, sub_self, mul_zero, zero_mul]
  have hroot₂ : x ≠ -r := by
    intro he; apply hq; rw [hfact, he, neg_add_cancel, mul_zero]
  have dL := hasDerivAt_logFactor_real (a := A) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-r)+1/(x-(-r)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg hf (add_neg_cancel r) hroot₁ hroot₂]
    ring)
  obtain ⟨hB₁,hG₁⟩ := folded_real_pole_pair (hasDerivAt_id' x) hr₁ ha hroot₁
  obtain ⟨hB₂,hG₂⟩ := folded_real_pole_pair (hasDerivAt_id' x) hr₂ ha hroot₂
  change HasDerivAt (B r) _ x at hB₁
  change HasDerivAt (B (-r)) _ x at hB₂
  change HasDerivAt (G r) (B r x*1/(x-a)) x at hG₁
  change HasDerivAt (G (-r)) (B (-r) x*1/(x-a)) x at hG₂
  have hE : HasDerivAt E (x-a)⁻¹ x := by
    have he := (Real.hasDerivAt_log (sub_ne_zero.2 ha)).comp x ((hasDerivAt_id' x).sub_const a)
    simpa [E, Real.log_abs, Function.comp_def] using he
  have hB := (hB₁.add hB₂).const_mul (b*p)
  have hG := (hG₁.add hG₂).const_mul (b*p)
  apply (((dl.sub hB).mul hE).add hG).congr_deriv
  change (b*p*(1/(x-r)+1/(x-(-r)))-b*p*(1/(x-r)+1/(x-(-r))))*E x +
    (L x-b*p*(B r x+B (-r) x))*(x-a)⁻¹+b*p*(B r x*1/(x-a)+B (-r) x*1/(x-a)) = _
  ring

end OSR.RubiExtension.Logarithms

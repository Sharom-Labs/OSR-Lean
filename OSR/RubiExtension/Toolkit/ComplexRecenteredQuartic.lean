module

public import OSR.RubiExtension.Toolkit.ComplexRecenteredCubic
import OSR.RubiExtension.Toolkit.ComplexSplitQuarticIntegral
import OSR.RubiExtension.Toolkit.SplitQuartic

@[expose] public section

/-! # Complex re-centering after the fixed reciprocal quartic substitution -/
namespace OSR.RubiExtension.Toolkit

open Filter Topology Polynomial

/-- The reciprocal chart is still fixed at the given branch. Its
rational coefficient is regular at the transformed anchor, even when
it has a genuine pole at the image of old infinity. The cubic lemma
then re-centers once, without a third chart. -/
theorem complex_split_quartic_recentered_near {s a b c q x : ℂ} {Y R : ℂ → ℂ}
    (has : a ≠ s) (hbs : b ≠ s) (hcs : c ≠ s)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hq : q ≠ 0)
    (hY : Y x ≠ 0) (hy : DifferentiableAt ℂ Y x)
    (hSq : ∀ᶠ t in 𝓝 x, Y t^2 = q*((t-s)*(t-a)*(t-b)*(t-c))) (hR : RationalGerm x R) :
    ∃ F : ℂ → ℂ, ∀ᶠ t in 𝓝 x, HasDerivAt F (R t/Y t) t := by
  let u (t : ℂ) := (t-s)⁻¹
  let w (v : ℂ) := s+v⁻¹
  let Z (v : ℂ) := v^2*Y (w v)
  let a' := (a-s)⁻¹
  let b' := (b-s)⁻¹
  let c' := (c-s)⁻¹
  let q' := q*(s-a)*(s-b)*(s-c)
  obtain ⟨hx,hu,hZ,hud,hZd,hZsq⟩ := complex_reciprocal_quartic_chart has hbs hcs hY hy hSq
  change Z (u x) = (u x)^2*Y x at hZ
  have hZ₀ : Z (u x) ≠ 0 := hZ ▸ mul_ne_zero (pow_ne_zero 2 hu) hY
  have hw (t : ℂ) : w (u t) = t := by simp [u,w]
  have hq' : q' ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hq (sub_ne_zero.mpr has.symm))
    (sub_ne_zero.mpr hbs.symm)) (sub_ne_zero.mpr hcs.symm)
  have hrg : RationalGerm (u x) w := by
    have h₀ : ((X : Polynomial ℂ).eval (u x)) ≠ 0 := by rw [eval_X]; exact hu
    simpa only [eval_X,eval_one,one_div,w] using (RationalGerm.constant s).add (RationalGerm.of_quotient 1 X h₀)
  have hRw : RationalGerm (w (u x)) R := by rwa [hw]
  obtain ⟨F,hF⟩ := complex_split_cubic_recentered_near
    (show a' ≠ b' from split_quartic_reciprocal_distinct hab)
    (show a' ≠ c' from split_quartic_reciprocal_distinct hac)
    (show b' ≠ c' from split_quartic_reciprocal_distinct hbc) hq' hZ₀ hZd.continuousAt hZsq (hRw.comp hrg)
  have huCont : Tendsto u (𝓝 x) (𝓝 (u x)) := hud.continuousAt.tendsto
  refine ⟨fun t => -(F (u t)),?_⟩
  filter_upwards [huCont.eventually hF,continuousAt_id.eventually_ne hx] with t hFt ht
  have hdu : HasDerivAt u (-(u t)^2) t := by
    have he := (hasDerivAt_inv (sub_ne_zero.mpr ht)).comp t ((hasDerivAt_id t).sub_const s)
    simpa [u,inv_pow,Function.comp_def] using he
  refine ((hFt.comp t hdu).neg).congr_deriv ?_
  have hut : u t ≠ 0 := inv_ne_zero (sub_ne_zero.mpr ht)
  change -((R (w (u t))/Z (u t))*(-(u t)^2)) = _
  simp only [Z,hw,mul_neg,neg_neg]
  rw [mul_comm ((u t)^2),← div_div,div_mul_cancel₀ _ (pow_ne_zero 2 hut)]

end OSR.RubiExtension.Toolkit

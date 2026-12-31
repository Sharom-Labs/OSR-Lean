module

public import OSR.RubiExtension.Chapter03.Section03_04.AlignedQuadratic
public import OSR.RubiExtension.Chapter03.Section03_04.ComplexPoleCoverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.RubiExtension.Chapter03.Section03_04.QuadraticChartDomains
import OSR.RubiExtension.Chapter03.Section03_04.RationalLogClosure

@[expose] public noncomputable section

/-! # Conditional quadratic-log simple-pole rules in the source variable -/

namespace OSR.RubiExtension.Logarithms

open OSR.FractionalPower
open Complex

def poleChartArgument (negative : Bool) (q z : ℂ) : ℂ :=
  if negative then q-z else z-q

private theorem pole_log_deriv {q x : ℂ} (negative : Bool)
    (h : poleChartArgument negative q x ∈ slitPlane) :
    HasDerivAt (fun t => log (poleChartArgument negative q t)) (1/(x-q)) x := by
  cases negative
  · exact ((Complex.hasDerivAt_log h).comp x ((hasDerivAt_id' x).sub_const q)).congr_deriv
      (by simp [poleChartArgument, one_div])
  · have hg := (hasDerivAt_id' x).const_sub q
    apply ((Complex.hasDerivAt_log h).comp x hg).congr_deriv
    change (q-x)⁻¹ * (-1) = _
    rw [show q-x = -(x-q) by ring, inv_neg, neg_mul_neg, mul_one, one_div]

private theorem pole_letter_derivs {q r x : ℂ} (recip : Bool)
    (hr : r ≠ q) (hq : x ≠ q) (hx : x ≠ r)
    (hz : (x-q)/(r-q) ∈ complexLetterChartDomain recip) :
    let Z := fun t => (t-q)/(r-q)
    HasDerivAt (fun t => complexLetterLog recip (Z t)) (1/(x-r)) x ∧
    HasDerivAt (fun t => complexLetterDilog recip (Z t))
      (complexLetterLog recip (Z x)*(1/(x-q))) x := by
  obtain ⟨hB,hG⟩ := complex_distinct_letter_on_chart (hasDerivAt_id' x) hr hq hx recip hz
  exact ⟨hB, hG.congr_deriv (by ring)⟩

private theorem finish_pole_deriv {L F : ℂ → ℂ} {x e h q : ℂ}
    (hh : h ≠ 0) (hq : q = -e/h) (dF : HasDerivAt F (L x * (1/(x-q))) x) :
    HasDerivAt (fun t => F t/h) (L x/(e+h*x)) x := by
  apply (dF.div_const h).congr_deriv
  have he : e+h*x = h*(x-q) := by rw [hq]; field_simp; ring
  simp only [he, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The distinct-pole rule permits both log letters to be arbitrary complex
roots. The three booleans fix the pole and the two dilogarithm charts. -/
def DistinctPoleConditionalStatement (negative leftRecip rightRecip : Bool) : Prop :=
  ∀ (a b c f g p e h x : ℂ), g ≠ 0 → h ≠ 0 →
  quadratic f g (-e/h) ≠ 0 →
  PowerExtension.complex.powDefined (quadratic f g x) p →
  logArgument PowerExtension.complex c 1 f g p x ∈ slitPlane →
  let q := -e/h
  let r := ComplexFunctions.sqrt (-f/g)
  let Z := fun t => (t-q)/(r-q)
  let W := fun t => (t-q)/(-r-q)
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  let E := fun t => log (poleChartArgument negative q t)
  poleChartArgument negative q x ∈ slitPlane →
  Z x ∈ complexLetterChartDomain leftRecip → W x ∈ complexLetterChartDomain rightRecip →
  HasDerivAt (fun t => ((L t-b*p*(complexLetterLog leftRecip (Z t)+
      complexLetterLog rightRecip (W t)))*E t +
      b*p*(complexLetterDilog leftRecip (Z t)+complexLetterDilog rightRecip (W t)))/h)
    (L x/(e+h*x)) x

/-- Differentiation under the literal result guards, without any selection
on the argument of the integrand. -/
theorem distinct_pole_conditional_chart_holds (negative leftRecip rightRecip : Bool) :
    DistinctPoleConditionalStatement negative leftRecip rightRecip := by
  intro a b c f g p e h x hg hh hpole hD hW
  dsimp only
  intro hE hZ hU
  let q := -e/h
  let r := ComplexFunctions.sqrt (-f/g)
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  have hrs : r^2 = -f/g := Complex.cpow_nat_inv_pow _ (n := 2) (by decide)
  have hf' : f = g*r*(-r) := by
    calc f = -(g*(-f/g)) := by field_simp
         _ = g*r*(-r) := by rw [← hrs]; ring
  have hfac (t : ℂ) : quadratic f g t = g*(t-r)*(t+r) := by rw [quadratic, hf']; ring
  have roots {t : ℂ} (ht : quadratic f g t ≠ 0) : t ≠ r ∧ t ≠ -r := by
    constructor <;> intro he <;> apply ht <;> rw [hfac, he] <;> ring
  obtain ⟨hqr,hqnr⟩ := roots hpole
  obtain ⟨hxr,hxnr⟩ := roots (PowerDerivativeLaws.complex.ne_zero _ _ hD)
  have hxq : x ≠ q := by
    intro he
    apply slitPlane_ne_zero hE
    cases negative <;> simp [poleChartArgument, he, q]
  have dL := hasDerivAt_logFactor_complex (a := a) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-r)+1/(x-(-r)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg hf' (add_neg_cancel r) hxr hxnr]
    ring)
  obtain ⟨dB,dG⟩ := pole_letter_derivs leftRecip hqr.symm hxq hxr hZ
  obtain ⟨dC,dH⟩ := pole_letter_derivs rightRecip hqnr.symm hxq hxnr hU
  have d := ((dl.sub ((dB.add dC).const_mul (b*p))).mul (pole_log_deriv negative hE)).add
    ((dG.add dH).const_mul (b*p))
  exact finish_pole_deriv hh rfl (d.congr_deriv (by simp only [Pi.sub_apply, Pi.add_apply]; ring))

/-- All eight written distinct-pole guards, jointly. The two signs and
reciprocal choices are kept as constants in their respective formulas. -/
theorem distinct_pole_conditional_chart_cover {q r x : ℂ}
    (hqr : q ≠ r) (hqnr : q ≠ -r) (hxq : x ≠ q) (hxr : x ≠ r) (hxnr : x ≠ -r) :
    ∃ negative leftRecip rightRecip : Bool,
      poleChartArgument negative q x ∈ slitPlane ∧
      (x-q)/(r-q) ∈ complexLetterChartDomain leftRecip ∧
      (x-q)/(-r-q) ∈ complexLetterChartDomain rightRecip := by
  obtain ⟨leftRecip, hZ⟩ := complex_letter_chart_neighborhood
    (T := id) continuousAt_id hqr.symm hxq hxr
  obtain ⟨rightRecip, hU⟩ := complex_letter_chart_neighborhood
    (T := id) continuousAt_id hqnr.symm hxq hxnr
  rcases slit_or_neg (sub_ne_zero.2 hxq) with h | h
  · exact ⟨false, leftRecip, rightRecip, h, hZ.self_of_nhds, hU.self_of_nhds⟩
  · refine ⟨true, leftRecip, rightRecip, ?_, hZ.self_of_nhds, hU.self_of_nhds⟩
    simpa [poleChartArgument, neg_sub] using h

theorem rubi_extension03_04_simple_pole_chart_dd_plus_holds_complex :
    DistinctPoleConditionalStatement false false false := distinct_pole_conditional_chart_holds false false false

theorem rubi_extension03_04_simple_pole_chart_dd_minus_holds_complex :
    DistinctPoleConditionalStatement true false false := distinct_pole_conditional_chart_holds true false false

theorem rubi_extension03_04_simple_pole_chart_dr_plus_holds_complex :
    DistinctPoleConditionalStatement false false true := distinct_pole_conditional_chart_holds false false true

theorem rubi_extension03_04_simple_pole_chart_dr_minus_holds_complex :
    DistinctPoleConditionalStatement true false true := distinct_pole_conditional_chart_holds true false true

theorem rubi_extension03_04_simple_pole_chart_rd_plus_holds_complex :
    DistinctPoleConditionalStatement false true false := distinct_pole_conditional_chart_holds false true false

theorem rubi_extension03_04_simple_pole_chart_rd_minus_holds_complex :
    DistinctPoleConditionalStatement true true false := distinct_pole_conditional_chart_holds true true false

theorem rubi_extension03_04_simple_pole_chart_rr_plus_holds_complex :
    DistinctPoleConditionalStatement false true true := distinct_pole_conditional_chart_holds false true true

theorem rubi_extension03_04_simple_pole_chart_rr_minus_holds_complex :
    DistinctPoleConditionalStatement true true true := distinct_pole_conditional_chart_holds true true true

/-- Conditional simple pole at a nonzero quadratic root. Only the other
root needs a dilogarithm chart; the coincident letter uses the square. -/
def CoincidentPoleConditionalStatement (negative recip : Bool) : Prop :=
  ∀ (a b c f g p e h x : ℂ), e ≠ 0 → h ≠ 0 →
  quadratic f g (-e/h) = 0 →
  PowerExtension.complex.powDefined (quadratic f g x) p →
  logArgument PowerExtension.complex c 1 f g p x ∈ slitPlane →
  let q := -e/h
  let Z := fun t => (t-q)/(-q-q)
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  let E := fun t => log (poleChartArgument negative q t)
  poleChartArgument negative q x ∈ slitPlane → Z x ∈ complexLetterChartDomain recip →
  HasDerivAt (fun t => ((L t-b*p*complexLetterLog recip (Z t))*E t -
    b*p*(E t)^2/2+b*p*complexLetterDilog recip (Z t))/h) (L x/(e+h*x)) x

theorem coincident_pole_conditional_chart_holds (negative recip : Bool) :
    CoincidentPoleConditionalStatement negative recip := by
  intro a b c f g p e h x he hh hpole hD hW
  dsimp only
  intro hE hZ
  let q := -e/h
  let L := logFactor PowerExtension.complex log a b c 1 f g p
  have hf' : f = g*q*(-q) := by
    change f+g*q^2 = 0 at hpole
    linear_combination hpole
  have hfac (t : ℂ) : quadratic f g t = g*(t-q)*(t+q) := by rw [quadratic, hf']; ring
  have hD₀ := PowerDerivativeLaws.complex.ne_zero _ _ hD
  have hg : g ≠ 0 := by intro hz; exact hD₀ (by rw [hfac, hz, zero_mul, zero_mul])
  have hxq : x ≠ q := by intro hz; exact hD₀ (by rw [hfac, hz, sub_self, mul_zero, zero_mul])
  have hxnr : x ≠ -q := by intro hz; exact hD₀ (by rw [hfac, hz, neg_add_cancel, mul_zero])
  have hqnr : -q ≠ q := by
    intro heq
    apply div_ne_zero (neg_ne_zero.2 he) hh
    apply (mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num))
    linear_combination -heq
  have dL := hasDerivAt_logFactor_complex (a := a) (b := b) (d := 1) (by simpa using hD) hW
  have dl : HasDerivAt L (b*p*(1/(x-q)+1/(x-(-q)))) x := dL.congr_deriv (by
    rw [show 2*b*p*g*x/quadratic f g x = 2*(b*p)*g*x/quadratic f g x by ring,
      quadratic_log_slope_at_roots hg hf' (add_neg_cancel q) hxq hxnr]
    ring)
  obtain ⟨dB,dG⟩ := pole_letter_derivs recip hqnr hxq hxnr hZ
  have dE := pole_log_deriv negative hE
  have d := (((dl.sub (dB.const_mul (b*p))).mul dE).sub
    (((dE.pow 2).const_mul (b*p)).div_const 2)).add (dG.const_mul (b*p))
  exact finish_pole_deriv hh rfl (d.congr_deriv (by simp only [Pi.sub_apply]; ring))

/-- Either signed pole logarithm, paired with either dilogarithm guard,
serves every regular point of the nonzero coincident-pole source. -/
theorem coincident_pole_conditional_chart_cover {q x : ℂ}
    (hq : -q ≠ q) (hxq : x ≠ q) (hxnr : x ≠ -q) :
    ∃ negative recip : Bool, poleChartArgument negative q x ∈ slitPlane ∧
      (x-q)/(-q-q) ∈ complexLetterChartDomain recip := by
  obtain ⟨recip, hZ⟩ := complex_letter_chart_neighborhood
    (T := id) continuousAt_id hq hxq hxnr
  rcases slit_or_neg (sub_ne_zero.2 hxq) with h | h
  · exact ⟨false, recip, h, hZ.self_of_nhds⟩
  · exact ⟨true, recip, by simpa [poleChartArgument, neg_sub] using h, hZ.self_of_nhds⟩

theorem rubi_extension03_04_simple_pole_at_root_chart_d_plus_holds_complex :
    CoincidentPoleConditionalStatement false false := coincident_pole_conditional_chart_holds false false

theorem rubi_extension03_04_simple_pole_at_root_chart_d_minus_holds_complex :
    CoincidentPoleConditionalStatement true false := coincident_pole_conditional_chart_holds true false

theorem rubi_extension03_04_simple_pole_at_root_chart_r_plus_holds_complex :
    CoincidentPoleConditionalStatement false true := coincident_pole_conditional_chart_holds false true

theorem rubi_extension03_04_simple_pole_at_root_chart_r_minus_holds_complex :
    CoincidentPoleConditionalStatement true true := coincident_pole_conditional_chart_holds true true

end OSR.RubiExtension.Logarithms

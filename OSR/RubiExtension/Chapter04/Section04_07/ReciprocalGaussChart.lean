module

public import OSR.Toolkit.Hypergeometric2F1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-! # Reciprocal Gauss chart for exponential secant and cosecant powers -/

namespace OSR.RubiExtension

open Complex (I)
open OSR.Toolkit

/-- Select the sign of the Gauss argument (`true` for cosecant). -/
def gaussSign (sine : Bool) : ℂ := if sine then 1 else -1

/-- The numerator of the reciprocal-exponential expression for the angular head. -/
def gaussScale (sine : Bool) : ℂ := if sine then 2*I else 2

noncomputable def gaussAngular (sine : Bool) (v : ℂ) : ℂ :=
  if sine then (Complex.sin v)⁻¹ else (Complex.cos v)⁻¹

noncomputable def gaussArgument (sine : Bool) (v : ℂ) : ℂ :=
  gaussSign sine * Complex.exp (-2*I*v)

noncomputable def gaussRate (r d : ℂ) (n : ℕ) : ℂ := r-I*n*d

noncomputable def gaussParameter (r d : ℂ) (n : ℕ) : ℂ := gaussRate r d n / (-2*I*d)

/-- The exact domain and derivative of the literal reciprocal chart. -/
def ReciprocalGaussChart : Prop :=
  ∀ (sine : Bool) (r c d x : ℂ) (n : ℕ), 0 < n → d ≠ 0 →
    ¬IsNonpositiveInteger (gaussParameter r d n) →
    1-gaussArgument sine (c+d*x) ∈ Complex.slitPlane →
    HasDerivAt (fun t => gaussScale sine^n * Complex.exp (-I*n*(c+d*t)) *
      Complex.exp (r*t) / gaussRate r d n *
      hypergeometric2F1 n (gaussParameter r d n) (1+gaussParameter r d n)
        (gaussArgument sine (c+d*t)))
      (Complex.exp (r*x) * gaussAngular sine (c+d*x)^n) x

private theorem reciprocal_angular_identity (sine : Bool) (v : ℂ) :
    gaussAngular sine v = gaussScale sine * Complex.exp (-I*v) / (1-gaussArgument sine v) := by
  have he : Complex.exp (-(2*I*v)) = Complex.exp (-(I*v)) * Complex.exp (-(I*v)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hh : Complex.exp (v*I) * Complex.exp (-(I*v)) = 1 := by
    rw [← Complex.exp_add, show v*I + -(I*v) = 0 by ring, Complex.exp_zero]
  have hh' : -(v*I) = -(I*v) := by ring
  have h : (if sine then Complex.sin v else Complex.cos v) *
      (gaussScale sine * Complex.exp (-I*v)) = 1-gaussArgument sine v := by
    cases sine
    · simp only [Bool.false_eq_true, ↓reduceIte, gaussScale, gaussArgument, gaussSign,
        Complex.cos, neg_mul, hh', he]
      linear_combination hh
    · simp only [↓reduceIte, gaussScale, gaussArgument, gaussSign, Complex.sin, neg_mul, hh', he]
      ring_nf
      rw [Complex.I_sq, neg_mul, one_mul]
      rw [show Complex.exp (I*v) = Complex.exp (v*I) by congr 1; ring]
      linear_combination hh
  have hn : gaussScale sine * Complex.exp (-I*v) ≠ 0 := by
    cases sine <;> simp [gaussScale, Complex.I_ne_zero, Complex.exp_ne_zero, mul_ne_zero]
  rw [← h, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_comm (gaussScale sine * _) _, mul_assoc,
    mul_inv_cancel₀ hn, mul_one]
  cases sine <;> rfl

/-- The reciprocal argument needs no assumption on the direct argument or on the slope ratio. -/
theorem reciprocal_gauss_chart_holds_complex : ReciprocalGaussChart := by
  intro sine r c d x n _ hd hb hz
  set k := gaussRate r d n
  set q := gaussParameter r d n
  have e : q * (-2*I*d) = k := by
    exact div_mul_cancel₀ _ (by simp [hd, Complex.I_ne_zero])
  have hk : k ≠ 0 := by
    rw [← e]
    exact mul_ne_zero (fun h => hb ⟨0, by simpa using h⟩) (by simp [hd, Complex.I_ne_zero])
  let v (t : ℂ) := c+d*t
  let z := gaussArgument sine (v x)
  have hv := ((hasDerivAt_id x).const_mul d).const_add c
  have h1 := (hv.const_mul (-I*n)).cexp
  have h2 := ((hasDerivAt_id x).const_mul r).cexp
  have h3 : HasDerivAt (fun t => gaussArgument sine (v t)) ((-2*I*d)*z) x := by
    refine ((hv.const_mul (-2*I)).cexp.const_mul (gaussSign sine)).congr_deriv ?_
    dsimp [z, v, gaussArgument]
    ring
  obtain ⟨f', hf, he⟩ := hypergeometric2F1_deriv hb (.inl hz)
  rw [add_comm 1 q]
  refine (((h1.const_mul (gaussScale sine^n)).mul h2).div_const k |>.mul (hf.comp x h3)).congr_deriv ?_
  rw [reciprocal_angular_identity, div_pow, mul_pow]
  rw [Complex.cpow_neg, Complex.cpow_natCast] at he
  rw [← Complex.exp_nat_mul]
  have hs : (n : ℂ) * (-I*v x) = -I*n*(c+d*x) := by dsimp [v]; ring
  rw [hs]
  dsimp only [Function.comp_def, id_eq, Pi.mul_apply]
  change _ = Complex.exp (r*x) * (gaussScale sine^n * Complex.exp (-I*n*(c+d*x)) / (1-z)^n)
  change z * f' + q * hypergeometric2F1 n q (q+1) z = q * ((1-z)^n)⁻¹ at he
  have ek : r-I*n*d = q*(-2*I*d) := e.symm
  simp only [div_eq_mul_inv, mul_one]
  have eqk : q*(-2*I*d)*k⁻¹ = 1 := by rw [e, mul_inv_cancel₀ hk]

  linear_combination
    (-2*I*d) * gaussScale sine^n * Complex.exp (-I*n*(c+d*x)) * Complex.exp (r*x) * k⁻¹ * he +
    gaussScale sine^n * Complex.exp (-I*n*(c+d*x)) * Complex.exp (r*x) * k⁻¹ *
      hypergeometric2F1 n q (q+1) z * ek +
    gaussScale sine^n * Complex.exp (-I*n*(c+d*x)) * Complex.exp (r*x) * ((1-z)^n)⁻¹ *
      eqk

/-- Reflection exchanges the two Gauss parameters, whose sum is the order. -/
theorem gauss_parameter_eq_order_sub_direct (r d : ℂ) (n : ℕ) (hd : d ≠ 0) :
    gaussParameter r d n = (n : ℂ) - ((n : ℂ)/2 + r/(2*I*d)) := by
  unfold gaussParameter gaussRate
  field_simp [hd, Complex.I_ne_zero]
  ring

/-- A nonpositive-integer parameter in either chart forces a rational slope ratio
for a nonzero harmonic. The two signs correspond to the two charts. -/
theorem gauss_harmonic_resonance_ratio (b d : ℂ) (n l : ℕ) (k : ℤ)
    (hd : d ≠ 0) (hk : k ≠ 0) :
    (((n : ℂ)/2 + (I*k*b)/(2*I*d) = -(l : ℂ)) →
      b/d = -((2*(l : ℂ)+n)/(k : ℂ))) ∧
    ((gaussParameter (I*k*b) d n = -(l : ℂ)) →
      b/d = (2*(l : ℂ)+n)/(k : ℂ)) := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  constructor
  · intro h
    field_simp [hd, hk']
    field_simp [hd, Complex.I_ne_zero] at h
    linear_combination h
  · intro h
    rw [gauss_parameter_eq_order_sub_direct _ _ _ hd] at h
    field_simp [hd, hk']
    field_simp [hd, Complex.I_ne_zero] at h
    linear_combination -h

/-- The released and reciprocal arguments multiply to one, for either pole sign. -/
theorem gauss_argument_mul_direct (sine : Bool) (v : ℂ) :
    (gaussSign sine * Complex.exp (2*I*v)) * gaussArgument sine v = 1 := by
  have hs : gaussSign sine * gaussSign sine = 1 := by cases sine <;> simp [gaussSign]
  unfold gaussArgument
  rw [mul_mul_mul_comm, hs, one_mul, ← Complex.exp_add]
  rw [show 2*I*v + -2*I*v = 0 by ring, Complex.exp_zero]

/-- A non-pole point on the direct cut lies strictly inside the reciprocal disk.
At the pole, both arguments equal `1`. -/
theorem gauss_slit_or_inv_slit {z : ℂ} (h : z ≠ 1) :
    1-z ∈ Complex.slitPlane ∨ 1-z⁻¹ ∈ Complex.slitPlane := by
  by_cases hz : 1-z ∈ Complex.slitPlane
  · exact Or.inl hz
  right
  rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, zero_sub, neg_ne_zero] at hz
  push Not at hz
  obtain ⟨hl, hi⟩ := hz
  have e : (z.re : ℂ) = z := by
    apply Complex.ext <;> simp [hi]
  have hlt : 1 < z.re := lt_of_le_of_ne (sub_nonpos.1 hl) (by
    intro a; apply h; rw [← e, ← a, Complex.ofReal_one])
  rw [← e, ← Complex.ofReal_inv, one_sub_ofReal_mem_slitPlane_iff]
  exact (inv_lt_one₀ (zero_lt_one.trans hlt)).2 hlt

/-- With the released parameter admissible, the fallback makes the *joint*
selection valid at exactly the direct slit points and the non-pole cut points
whose reciprocal parameter is admissible. -/
theorem gauss_chart_coverage (sine : Bool) (v q : ℂ)
    (h : gaussSign sine * Complex.exp (2*I*v) ≠ 1) :
    (1-(gaussSign sine * Complex.exp (2*I*v)) ∈ Complex.slitPlane ∨
      (¬IsNonpositiveInteger q ∧ 1-gaussArgument sine v ∈ Complex.slitPlane)) ↔
    (1-(gaussSign sine * Complex.exp (2*I*v)) ∈ Complex.slitPlane ∨ ¬IsNonpositiveInteger q) := by
  have he := gauss_argument_mul_direct sine v
  have hi : (gaussSign sine * Complex.exp (2*I*v))⁻¹ = gaussArgument sine v := by
    exact inv_eq_of_mul_eq_one_right he
  have hc := gauss_slit_or_inv_slit h
  rw [hi] at hc
  tauto

/-- The shared exceptional point of the two slit charts is precisely an angular pole. -/
theorem gauss_direct_eq_one_iff_pole (sine : Bool) (v : ℂ) :
    gaussSign sine * Complex.exp (2*I*v) = 1 ↔
    (if sine then Complex.sin v else Complex.cos v) = 0 := by
  have he := gauss_argument_mul_direct sine v
  have h : gaussSign sine * Complex.exp (2*I*v) = 1 ↔ gaussArgument sine v = 1 := by
    constructor <;> intro hz <;> simp [hz] at he <;> exact he
  rw [h]
  have hn : gaussScale sine * Complex.exp (-I*v) ≠ 0 := by
    cases sine <;> simp [gaussScale, Complex.I_ne_zero, Complex.exp_ne_zero, mul_ne_zero]
  have ha := reciprocal_angular_identity sine v
  have hb : gaussAngular sine v = (if sine then Complex.sin v else Complex.cos v)⁻¹ := by
    cases sine <;> rfl
  rw [hb] at ha
  constructor
  · intro h; simp [h] at ha; exact ha
  · intro h
    rw [h, inv_zero] at ha
    exact (sub_eq_zero.1 ((div_eq_zero_iff.1 ha.symm).resolve_left hn)).symm

end OSR.RubiExtension

module

public import OSR.Toolkit.ReductionFormula
public import OSR.FractionalPower.PrincipalValues.TurnedBranch
public import OSR.Toolkit.EllipticRoot
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.SignCalc
public import OSR.Toolkit.TrigonometricRadicands
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.SquareRootCalc
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

/-!
# More laws of the turned branch

The laws of square roots, elliptic radicands, and exponential bases hold for every small angle.  Laws that need a
cut that is symmetric under conjugation do not: for `u = 1 + z` and `v = 1 - z` the principal power `(u v)^p` is `u^p v^p`,
but not for the turned one (`PowerOfConjugatesLaw`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

section

variable {δ : ℝ} {u : ℂ}

theorem exp_turnedLog (hu : u ≠ 0) (δ : ℝ) : Complex.exp (turnedLog δ u) = u := by
  rw [turnedLog, ite_eq_right hu, Complex.exp_add, Complex.exp_log (mul_ne_zero hu (turn_ne_zero δ)), mul_assoc, turn_mul_exp, mul_one]

theorem turnedPower_eq_exp (hu : u ≠ 0) (δ : ℝ) (p : ℂ) : turnedPower δ u p = Complex.exp (turnedLog δ u * p) := by
  rw [turnedPower, turnedLog, ite_eq_right hu, Complex.cpow_def_of_ne_zero (mul_ne_zero hu (turn_ne_zero δ)), ← Complex.exp_add, add_mul]

theorem turnedLog_im (hu : u ≠ 0) (δ : ℝ) : (turnedLog δ u).im = (u * turn δ).arg + δ := by
  simp [turnedLog, hu, Complex.log_im]

theorem turnedLog_exp {z : ℂ} (h1 : δ - Real.pi < z.im) (h2 : z.im ≤ δ + Real.pi) : turnedLog δ (Complex.exp z) = z := by
  have h : Complex.exp z * turn δ = Complex.exp (z - δ * Complex.I) := by rw [sub_eq_add_neg, Complex.exp_add, turn]
  have him : (z - δ * Complex.I).im = z.im - δ := by simp
  rw [turnedLog, ite_eq_right (Complex.exp_ne_zero z), h, Complex.log_exp (by rw [him]; linarith) (by rw [him]; linarith)]
  ring

theorem mul_turn_mem_slitPlane_iff (hu : u ≠ 0) : u * turn δ ∈ Complex.slitPlane ↔ (turnedLog δ u).im < δ + Real.pi := by
  rw [turnedLog_im hu, Complex.mem_slitPlane_iff_arg]
  have := Complex.arg_le_pi (u * turn δ)
  constructor
  · rintro ⟨h, -⟩
    linarith [lt_of_le_of_ne this h]
  · exact fun h => ⟨by linarith, mul_ne_zero hu (turn_ne_zero δ)⟩

theorem lt_turnedLog_im (hu : u ≠ 0) : δ - Real.pi < (turnedLog δ u).im := by
  rw [turnedLog_im hu]; linarith [Complex.neg_pi_lt_arg (u * turn δ)]

theorem turnedLog_ofReal {r : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hr : 0 < r) : turnedLog δ (r : ℂ) = (Real.log r : ℂ) := by
  have := turnedLog_exp (δ := δ) (z := (Real.log r : ℂ)) (by simp; linarith [Real.pi_gt_three]) (by simp; linarith [Real.pi_pos])
  rwa [← Complex.ofReal_exp, Real.exp_log hr] at this

end

section

variable (E : HeadInterpretation ℂ) {δ : ℝ}

private theorem exists_real_of_lt {c : ℂ} (h : FieldInterpretation.complex.lt 0 c) : ∃ r : ℝ, 0 < r ∧ c = r :=
  ⟨c.re, by simpa using h.2.2, Complex.ext (by simp) (by simpa using h.2.1)⟩

private theorem two_is_integer : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)

private theorem off_cut_real (h0 : 0 < δ) (h1 : δ < 1) {r : ℝ} (hr : 0 < r) : (r : ℂ) * turn δ ∈ Complex.slitPlane := by
  rw [mul_turn_mem_slitPlane_iff (Complex.ofReal_ne_zero.2 hr.ne'), turnedLog_ofReal h0 h1 hr, Complex.ofReal_im]
  linarith [Real.pi_pos]

private theorem root_real (h0 : 0 < δ) (h1 : δ < 1) {r : ℝ} (hr : 0 < r) : turnedPower δ (r : ℂ) 2⁻¹ = (Real.sqrt r : ℂ) := by
  rw [turnedPower_eq_exp (Complex.ofReal_ne_zero.2 hr.ne'), turnedLog_ofReal h0 h1 hr, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]
  push_cast
  norm_num

/-- A power of a product with a positive factor. -/
private theorem mul_real (h0 : 0 < δ) (h1 : δ < 1) {r : ℝ} (hr : 0 < r) {u : ℂ} (hu : u ≠ 0) :
    turnedLog δ (r * u) = Real.log r + turnedLog δ u := by
  have h := lt_turnedLog_im (δ := δ) hu
  have h' : (turnedLog δ u).im ≤ δ + Real.pi := by rw [turnedLog_im hu]; linarith [Complex.arg_le_pi (u * turn δ)]
  have := turnedLog_exp (δ := δ) (z := Real.log r + turnedLog δ u) (by simpa using h) (by simpa using h')
  rwa [Complex.exp_add, exp_turnedLog hu, ← Complex.ofReal_exp, Real.exp_log hr] at this

theorem SquareRootLaws.turned (h0 : 0 < δ) (h1 : δ < 1) : SquareRootLaws (FieldInterpretation.turned E δ) := by
  have L := InterpretationLaws.turned_of_pos E h0 h1
  refine ⟨L.root_sq, fun u hu h => ?_, fun c hc => ?_, fun c hc => ?_, ?_, fun c hc => ?_⟩
  · have hd : (PowerExtension.turned E δ).powDefined u 2⁻¹ := .inl (hu.2.resolve_right h)
    have h2 := L.pow.deriv u 2⁻¹ hd
    refine h2.congr_deriv ?_
    change 2⁻¹ * turnedPower δ u (2⁻¹ - 1) = 2⁻¹ * (turnedPower δ u 2⁻¹)⁻¹
    rw [turnedPower_eq_exp h, turnedPower_eq_exp h, ← Complex.exp_neg]
    congr 2; ring
  · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt hc
    refine ⟨⟨two_is_integer, .inl (off_cut_real h0 h1 hr)⟩, ?_⟩
    change turnedPower δ (r : ℂ) 2⁻¹ ≠ 0
    rw [root_real h0 h1 hr]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hr).ne'
  · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt hc
    have hp := Real.pi_pos
    refine ⟨⟨two_is_integer, .inl ?_⟩, ?_⟩
    · change ((Real.pi : ℂ) * (r : ℂ)) * turn δ ∈ _
      rw [← Complex.ofReal_mul]; exact off_cut_real h0 h1 (mul_pos hp hr)
    · change turnedPower δ ((Real.pi : ℂ) * (r : ℂ)) 2⁻¹ = turnedPower δ (Real.pi : ℂ) 2⁻¹ * turnedPower δ (r : ℂ) 2⁻¹
      rw [← Complex.ofReal_mul, root_real h0 h1 (mul_pos hp hr), root_real h0 h1 hp, root_real h0 h1 hr, Real.sqrt_mul hp.le,
        Complex.ofReal_mul]
  · change turnedPower δ (Real.pi : ℂ) 2⁻¹ ≠ 0
    rw [root_real h0 h1 Real.pi_pos]
    exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 Real.pi_pos).ne'
  · exact (SquareRootLaws.complex E).neg_pos c hc

theorem SignSymmetryLaws.turned (h0 : 0 < δ) (h1 : δ < 1) : SignSymmetryLaws (FieldInterpretation.turned E δ) := by
  have S := SignSymmetryLaws.complex E
  have R := SquareRootLaws.turned E h0 h1
  have hp := (R.pos (Real.pi : ℂ) ⟨by simp, by simp, by simpa using Real.pi_pos⟩).1
  exact ⟨S.sin_neg, S.cos_neg, S.pi_ne, hp, R.pi_ne, R.sq _ hp, S.lt_int⟩

theorem ExponentialBaseLaws.turned (δ : ℝ) : ExponentialBaseLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) where
  rigid F q t hq h := by
    by_cases hF : F * turn δ ∈ Complex.slitPlane
    · have h0 : F ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero hF)
      exact .inr ⟨h0, fun p => ⟨.inl hF, turnedPower_eq_exp h0 δ p⟩⟩
    · exact .inl (eventually_eq_of_continuousAt_of_eventually_int hq (h.mono fun v hv => (hv.resolve_left hF).2))
  ln_ne F hF h1 h0 := h1 (by
    have h2 : turnedLog δ F = 0 := h0
    rw [← exp_turnedLog hF δ, h2, Complex.exp_zero])

theorem EllipticRadicandLaws.turned (h0 : 0 < δ) (h1 : δ < 1) :
    EllipticRadicandLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) := by
  have C := EllipticRadicandLaws.complex E
  have R := SquareRootLaws.turned E h0 h1
  have hpi := Real.pi_gt_three
  have off : ∀ {u : ℂ}, (FieldInterpretation.turned E δ).rootDefined u 2 → u ≠ 0 → (turnedLog δ u).im < δ + Real.pi := fun h hu =>
    (mul_turn_mem_slitPlane_iff hu).1 (h.2.resolve_right hu)
  have root : ∀ {u : ℂ}, u ≠ 0 → turnedPower δ u 2⁻¹ = Complex.exp (turnedLog δ u * 2⁻¹) := fun hu => turnedPower_eq_exp hu δ _
  have him : ∀ z : ℂ, (z * 2⁻¹).im = z.im / 2 := fun z => by
    rw [show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_mul_ofReal]; ring
  refine ⟨R.sq, fun d hd => ⟨(R.pos d hd).1, ?_⟩, fun d u hd hu => ?_, fun h => ?_, fun u hu h => ?_, fun u hu h => ?_, fun u hu h => ?_,
    fun u n hn hu => ⟨two_is_integer, ?_⟩, C.not_quarter, fun u p hu h => .inl (hu.2.resolve_right h), C.two_ne, C.one_pos, ?_, C.neg_pos⟩
  · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt hd
    exact Complex.ofReal_ne_zero.2 hr.ne'
  · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt hd
    have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
    by_cases h : u = 0
    · subst h
      refine ⟨⟨two_is_integer, .inr rfl⟩, ?_⟩
      change turnedPower δ ((r : ℂ) * 0) 2⁻¹ = turnedPower δ (r : ℂ) 2⁻¹ * turnedPower δ 0 2⁻¹
      rw [mul_zero, turnedPower_zero, Complex.zero_cpow (by norm_num), mul_zero]
    · have h2 := off hu (mul_ne_zero hr' h)
      rw [mul_real h0 h1 hr h] at h2
      refine ⟨⟨two_is_integer, .inl ((mul_turn_mem_slitPlane_iff h).2 (by simpa using h2))⟩, ?_⟩
      change turnedPower δ ((r : ℂ) * u) 2⁻¹ = turnedPower δ (r : ℂ) 2⁻¹ * turnedPower δ u 2⁻¹
      rw [root (mul_ne_zero hr' h), root hr', root h, mul_real h0 h1 hr h, turnedLog_ofReal h0 h1 hr, ← Complex.exp_add, add_mul]
  · -- The points `-s e^(iδ)` on the cut tend to 0.
    have h2 : Tendsto (fun n : ℕ => -(((1 / ((n : ℝ) + 1) : ℝ)) : ℂ) * Complex.exp (δ * Complex.I)) atTop (𝓝 0) := by
      have := ((Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).neg.mul_const
        (Complex.exp (δ * Complex.I))
      simpa using this
    obtain ⟨n, hn⟩ := (h2.eventually h).exists
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases hn.2 with hn | hn
    · rw [mul_assoc, mul_comm (Complex.exp _), turn_mul_exp, mul_one, ← Complex.ofReal_neg, Complex.ofReal_mem_slitPlane] at hn
      linarith
    · rw [mul_eq_zero, neg_eq_zero, Complex.ofReal_eq_zero] at hn
      exact hn.elim hp.ne' (Complex.exp_ne_zero _)
  · change turnedPower δ u 2⁻¹ = turnedPower δ u 4⁻¹ ^ 2
    rw [root h, turnedPower_eq_exp h, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  · change turnedPower δ (turnedPower δ u 2⁻¹) 2⁻¹ = turnedPower δ u 4⁻¹
    have a := off hu h
    have b := lt_turnedLog_im (δ := δ) h
    rw [root h, root (Complex.exp_ne_zero _), turnedLog_exp (by rw [him]; linarith) (by rw [him]; linarith), turnedPower_eq_exp h]
    congr 1; ring
  · change turnedPower δ (turnedPower δ u 2⁻¹)⁻¹ 2⁻¹ = (turnedPower δ u 4⁻¹)⁻¹
    have a := off hu h
    have b := lt_turnedLog_im (δ := δ) h
    rw [root h, ← Complex.exp_neg, root (Complex.exp_ne_zero _),
      turnedLog_exp (by rw [Complex.neg_im, him]; linarith) (by rw [Complex.neg_im, him]; linarith), turnedPower_eq_exp h, ← Complex.exp_neg]
    congr 1; ring
  · rcases hu with hu | ⟨-, k, hk⟩
    · exact .inl hu
    · exact absurd ((FieldInterpretation.toInt?_eq _ _ _).2 hk) (C.not_quarter n k hn)
  · have := root_real h0 h1 one_pos
    rw [Complex.ofReal_one, Real.sqrt_one, Complex.ofReal_one] at this
    exact this

private theorem mul_mem_slitPlane {r : ℝ} (hr : 0 < r) (z : ℂ) : (r : ℂ) * z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp [Complex.mem_slitPlane_iff, hr, hr.ne']

theorem InterpretationLawsNearPoint.turned (h0 : 0 < δ) (h1 : δ < 1) :
    InterpretationLawsNearPoint (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) := by
  have L := InterpretationLaws.turned_of_pos E h0 h1
  have N := InterpretationLawsNearPoint.complex
  have R := EllipticRadicandLaws.turned E h0 h1
  refine ⟨L, fun e u p h hu => ?_, fun e u p h he hu => ?_, fun f f' t hf hd hf' h2 => R.radicand_ne hf (hf' h2) hd h2, fun u hu => ?_,
    N.lt_mul, N.lt_inv, N.lt_neg, N.lt_nat⟩
  · have hd : (PowerExtension.turned E δ).powDefined u p := by
      rcases hu with hu | ⟨hu, k, hk⟩
      · rcases h with ⟨k, hk⟩ | he
        · exact .inr ⟨right_ne_zero_of_mul (left_ne_zero_of_mul (Complex.slitPlane_ne_zero hu)), k, hk⟩
        · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt he
          exact .inl ((mul_mem_slitPlane hr _).1 (by rwa [mul_assoc] at hu))
      · exact .inr ⟨right_ne_zero_of_mul hu, k, hk⟩
    exact ⟨(L.alg.mul_base e u p h hu hd).1, hd, (L.alg.mul_base e u p h hu hd).2⟩
  · rcases hu with hu | ⟨hu, k, hk⟩
    · rcases h with ⟨k, hk⟩ | he'
      · exact .inr ⟨mul_ne_zero he (left_ne_zero_of_mul (Complex.slitPlane_ne_zero hu)), k, hk⟩
      · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt he'
        exact .inl (by rw [mul_assoc]; exact (mul_mem_slitPlane hr _).2 hu)
    · exact .inr ⟨mul_ne_zero he hu, k, hk⟩
  · obtain ⟨r, hr, rfl⟩ := exists_real_of_lt hu
    change FieldInterpretation.complex.lt 0 (turnedPower δ (r : ℂ) 2⁻¹)
    rw [root_real h0 h1 hr]
    exact ⟨by simp, by simp, by simpa using hr⟩

theorem _root_.OSR.Toolkit.QuadraticRadicandNonzeroLaw.turned (h0 : 0 < δ) (h1 : δ < 1) :
    OSR.Toolkit.QuadraticRadicandNonzeroLaw (FieldInterpretation.turned E δ) where
  quadratic a b c t h hd := by
    have hq : HasStrictDerivAt (fun v : ℂ => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
      have := ((hasStrictDerivAt_id t).const_mul b).const_add a |>.add (((hasStrictDerivAt_id t).fun_pow 2).const_mul c)
      exact this.congr_deriv (by simp; ring)
    exact (InterpretationLawsNearPoint.turned (E := E) h0 h1).radicand _ _ t hq h fun h0 h2 =>
      hd (by linear_combination (b + 2 * c * t) * h2 - 4 * c * h0)

theorem PolynomialLawsNearPoint.turned (h0 : 0 < δ) (h1 : δ < 1) :
    PolynomialLawsNearPoint (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) :=
  ⟨InterpretationLawsNearPoint.turned E h0 h1, (PolynomialLawsNearPoint.complexWithHeads E).lt_intCast,
    fun _ _ _ hp h => h.elim .inl fun ⟨_, k, hk⟩ => (hp ⟨k, hk⟩).elim⟩

theorem TrigLawsNearPoint.turned (h0 : 0 < δ) (h1 : δ < 1) :
    TrigLawsNearPoint (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) :=
  ⟨InterpretationLawsNearPoint.turned E h0 h1, Complex.hasStrictDerivAt_sin, Complex.hasStrictDerivAt_cos⟩

end

/-- With the turned branch, a base with a power whose exponent is no integer has a square root. -/
theorem root_defined_of_pow_defined_of_not_int_turned (E : HeadInterpretation ℂ) (δ : ℝ) (u p : ℂ)
    (h : (PowerExtension.turned E δ).powDefined u p) (hp : ¬ ∃ k : ℤ, p = k) : (FieldInterpretation.turned E δ).rootDefined u 2 :=
  ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), .inl (h.resolve_right fun h => hp h.2)⟩

end OSR.FractionalPower

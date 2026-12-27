module

public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Powers over ℂ with the branch cut turned by a small angle

`PowerExtension.turned E δ`: the cut of the logarithm, the square root, and the powers is the ray at the angle `π + δ`
instead of the negative reals.  The laws of the rule proofs hold for it (`InterpretationLaws.turned`), so a proof for every
interpretation with these laws is one for it.  Negative reals are off the turned cut and keep their principal values
(`turnedPower_eq_cpow`).
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit Filter Topology

/-- The number of absolute value 1 at the angle `-δ`. -/
noncomputable def turn (δ : ℝ) : ℂ := Complex.exp (-(δ * Complex.I))

theorem turn_ne_zero (δ : ℝ) : turn δ ≠ 0 := Complex.exp_ne_zero _

theorem turn_mul_exp (δ : ℝ) : turn δ * Complex.exp (δ * Complex.I) = 1 := by
  rw [turn, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- The power with the cut at the angle `π + δ`. -/
noncomputable def turnedPower (δ : ℝ) (u p : ℂ) : ℂ := (u * turn δ) ^ p * Complex.exp (δ * Complex.I * p)

open Classical in
/-- The logarithm with the cut at the angle `π + δ`. -/
noncomputable def turnedLog (δ : ℝ) (u : ℂ) : ℂ := Complex.log (u * turn δ) + if u = 0 then 0 else δ * Complex.I

theorem mul_turn {u : ℂ} (hu : u ≠ 0) (δ : ℝ) : u * turn δ = Complex.exp (Complex.log u - δ * Complex.I) := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_log hu, turn]

/-- Between the two cuts nothing changes: here `u` may be a negative real, for `0 < δ`. -/
theorem log_mul_turn {u : ℂ} {δ : ℝ} (hu : u ≠ 0) (h1 : -Real.pi < u.arg - δ) (h2 : u.arg - δ < Real.pi) :
    Complex.log (u * turn δ) = Complex.log u - δ * Complex.I := by
  rw [mul_turn hu, Complex.log_exp] <;> simp [Complex.log_im] <;> linarith

theorem mul_turn_mem_slitPlane {u : ℂ} {δ : ℝ} (hu : u ≠ 0) (h1 : -Real.pi < u.arg - δ) (h2 : u.arg - δ < Real.pi) :
    u * turn δ ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, mul_ne_zero hu (turn_ne_zero δ)⟩
  have := congrArg Complex.im (log_mul_turn hu h1 h2)
  rw [Complex.log_im, h] at this
  simp [Complex.log_im] at this
  linarith

theorem turnedLog_eq_log {u : ℂ} {δ : ℝ} (hu : u ≠ 0) (h1 : -Real.pi < u.arg - δ) (h2 : u.arg - δ < Real.pi) :
    turnedLog δ u = Complex.log u := by rw [turnedLog, log_mul_turn hu h1 h2, ite_eq_right hu]; ring

theorem turnedPower_eq_cpow {u : ℂ} {δ : ℝ} (hu : u ≠ 0) (h1 : -Real.pi < u.arg - δ) (h2 : u.arg - δ < Real.pi) (p : ℂ) :
    turnedPower δ u p = u ^ p := by
  rw [turnedPower, Complex.cpow_def_of_ne_zero (mul_ne_zero hu (turn_ne_zero δ)), log_mul_turn hu h1 h2,
    Complex.cpow_def_of_ne_zero hu, ← Complex.exp_add]
  congr 1; ring

theorem turnedPower_zero (δ : ℝ) (p : ℂ) : turnedPower δ 0 p = 0 ^ p := by
  by_cases hp : p = 0
  · simp [turnedPower, hp]
  · simp [turnedPower, hp]

theorem turnedPower_intCast (δ : ℝ) (u : ℂ) (k : ℤ) : turnedPower δ u k = u ^ k := by
  have h : Complex.exp (δ * Complex.I * k) = Complex.exp (δ * Complex.I) ^ k := by
    rw [← Complex.exp_int_mul, mul_comm]
  rw [turnedPower, Complex.cpow_intCast, h, ← mul_zpow, mul_assoc, turn_mul_exp, mul_one]

/-- `FieldInterpretation.complex` with the logarithm and the square root of the turned branch. -/
noncomputable def _root_.OSR.FieldInterpretation.turned (E : HeadInterpretation ℂ) (δ : ℝ) : FieldInterpretation ℂ :=
  { FieldInterpretation.complex.withHeadInterpretation E with
    ln := turnedLog δ
    root := fun z _ => turnedPower δ z 2⁻¹
    rootDefined := fun z n => intValue? n = some 2 ∧ (z * turn δ ∈ Complex.slitPlane ∨ z = 0) }

/-- `PowerExtension.complexWithHeads` with the turned branch. -/
noncomputable def PowerExtension.turned (E : HeadInterpretation ℂ) (δ : ℝ) : PowerExtension (FieldInterpretation.turned E δ) where
  pow := turnedPower δ
  powDefined u p := u * turn δ ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)

theorem PowerDerivativeLaws.turned (E : HeadInterpretation ℂ) (δ : ℝ) :
    PowerDerivativeLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) where
  ne_zero u p h := h.elim (fun h => left_ne_zero_of_mul (Complex.slitPlane_ne_zero h)) (·.1)
  int_defined u k h := .inr ⟨h, k, rfl⟩
  shift_defined u p k h := h.imp id fun ⟨h, j, hj⟩ => ⟨h, j + k, by rw [hj]; push_cast; ring⟩
  pow_add_int u p k h := by
    have := PowerDerivativeLaws.complex.pow_add_int (u * turn δ) p k (mul_ne_zero h (turn_ne_zero δ))
    change (u * turn δ) ^ (p + k) = (u * turn δ) ^ p * (u * turn δ) ^ k at this
    change turnedPower δ u (p + k) = turnedPower δ u p * u ^ k
    rw [← turnedPower_intCast δ u k]
    simp only [turnedPower, this, Complex.cpow_intCast, mul_add, Complex.exp_add]
    ring
  pow_int u k := turnedPower_intCast δ u k
  deriv u p h := by
    have e : (fun w => turnedPower δ w p) = fun w => (w * turn δ) ^ p * Complex.exp (δ * Complex.I * p) := rfl
    have h' : PowerExtension.complex.powDefined (u * turn δ) p :=
      h.imp id fun ⟨h, k, hk⟩ => ⟨mul_ne_zero h (turn_ne_zero δ), k, hk⟩
    have d := ((PowerDerivativeLaws.complex.deriv _ p h').comp u ((hasDerivAt_id u).mul_const (turn δ))).mul_const
      (Complex.exp (δ * Complex.I * p))
    change HasDerivAt (fun w => (w * turn δ) ^ p * Complex.exp (δ * Complex.I * p)) (p * turnedPower δ u (p - 1)) u
    refine d.congr_deriv ?_
    change p * (u * turn δ) ^ (p - 1) * (1 * turn δ) * Complex.exp (δ * Complex.I * p) =
      p * ((u * turn δ) ^ (p - 1) * Complex.exp (δ * Complex.I * (p - 1)))
    rw [show δ * Complex.I * (p - 1) = -(δ * Complex.I) + δ * Complex.I * p by ring, Complex.exp_add, ← turn]
    ring
  defined_nhds u p h := by
    rcases h with h | ⟨h, k, hk⟩
    · have c : ContinuousAt (fun w : ℂ => w * turn δ) u := by fun_prop
      exact (c.eventually (Complex.isOpen_slitPlane.mem_nhds h)).mono fun _ => .inl
    · exact (eventually_ne_nhds h).mono fun _ hw => .inr ⟨hw, k, hk⟩

theorem PowerAlgebraLaws.turned (E : HeadInterpretation ℂ) {δ : ℝ} (h0 : -Real.pi < δ) (h1 : δ < Real.pi) :
    PowerAlgebraLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) := by
  have A := PowerAlgebraLaws.complex
  have T := turn_ne_zero δ
  have D : ∀ {u p : ℂ}, (PowerExtension.turned E δ).powDefined u p → PowerExtension.complex.powDefined (u * turn δ) p :=
    fun h => h.imp id fun ⟨h, k, hk⟩ => ⟨mul_ne_zero h T, k, hk⟩
  have D' : ∀ {u p : ℂ}, PowerExtension.complex.powDefined (u * turn δ) p → (PowerExtension.turned E δ).powDefined u p :=
    fun h => h.imp id fun ⟨h, k, hk⟩ => ⟨left_ne_zero_of_mul h, k, hk⟩
  refine ⟨fun u p q hp hq => ?_, fun u p k hp => ?_, fun u p hp => ?_, fun e u p he h hu => ?_, fun F p hF => ?_⟩
  · obtain ⟨d, e⟩ := A.add _ p q (D hp) (D hq)
    refine ⟨D' d, ?_⟩
    change (u * turn δ) ^ (p + q) = (u * turn δ) ^ p * (u * turn δ) ^ q at e
    change turnedPower δ u (p + q) = turnedPower δ u p * turnedPower δ u q
    simp only [turnedPower, e, mul_add, Complex.exp_add]
    ring
  · obtain ⟨d, e⟩ := A.mul_int _ p k (D hp)
    refine ⟨D' d, ?_⟩
    change (u * turn δ) ^ (p * k) = ((u * turn δ) ^ p) ^ k at e
    change turnedPower δ u (p * k) = turnedPower δ u p ^ k
    rw [turnedPower, turnedPower, e, mul_zpow, ← Complex.exp_int_mul]
    congr 2; ring
  · exact mul_ne_zero (A.ne_zero _ _ (D hp)) (Complex.exp_ne_zero _)
  · rcases he with ⟨k, rfl⟩ | he
    · have hne := (PowerDerivativeLaws.turned E δ).ne_zero _ _ h
      refine ⟨.inr ⟨left_ne_zero_of_mul hne, k, rfl⟩, ?_⟩
      change turnedPower δ (e * u) k = turnedPower δ e k * turnedPower δ u k
      simp only [turnedPower_intCast, mul_zpow]
    · obtain ⟨-, him, hre⟩ := he
      simp only [Complex.zero_re] at hre
      have hz : e.arg = 0 := by
        rw [show e = ((e.re : ℝ) : ℂ) from Complex.ext rfl him]; exact Complex.arg_ofReal_of_nonneg hre.le
      have he0 : e ≠ 0 := fun h => by simp [h] at hre
      have a1 : -Real.pi < e.arg - δ := by rw [hz]; linarith
      have a2 : e.arg - δ < Real.pi := by rw [hz]; linarith
      have hd : PowerExtension.complex.powDefined (e * (u * turn δ)) p := by rw [← mul_assoc]; exact D h
      have m := (A.mul_base e (u * turn δ) p (.inr ⟨by simp, him, by simpa using hre⟩) hd (D hu)).2
      change (e * (u * turn δ)) ^ p = e ^ p * (u * turn δ) ^ p at m
      refine ⟨.inl (mul_turn_mem_slitPlane he0 a1 a2), ?_⟩
      change turnedPower δ (e * u) p = turnedPower δ e p * turnedPower δ u p
      rw [turnedPower_eq_cpow he0 a1 a2, turnedPower, turnedPower, mul_assoc e, m, mul_assoc]
  · have hF : F ≠ 0 := hF
    have d := (A.const_base (F * turn δ) p (mul_ne_zero hF T)).mul
      (((hasDerivAt_id p).const_mul (δ * Complex.I)).cexp)
    change HasDerivAt (fun q => (F * turn δ) ^ q * Complex.exp (δ * Complex.I * q)) (turnedPower δ F p * turnedLog δ F) p
    refine d.congr_deriv (Eq.symm ?_)
    rw [turnedLog, ite_eq_right hF]
    change (F * turn δ) ^ p * Complex.exp (δ * Complex.I * p) * (Complex.log (F * turn δ) + δ * Complex.I) =
      (F * turn δ) ^ p * Complex.log (F * turn δ) * Complex.exp (δ * Complex.I * p) +
        (F * turn δ) ^ p * (Complex.exp (δ * Complex.I * p) * (δ * Complex.I * 1))
    ring

theorem InterpretationLaws.turned (E : HeadInterpretation ℂ) {δ : ℝ} (h0 : -Real.pi < δ) (h1 : δ < Real.pi) :
    InterpretationLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) := by
  have L := InterpretationLaws.complex
  have T := TrigAndExpLaws.complexWithHeads E
  have half : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have K := PowerDerivativeLaws.turned E δ
  have A := PowerAlgebraLaws.turned E h0 h1
  refine ⟨K, A, { T with }, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u h
    change turnedPower δ u 2⁻¹ ^ 2 = u
    by_cases hu : u = 0
    · simp [hu, turnedPower_zero]
    · have := (A.mul_int u 2⁻¹ 2 (.inl (h.2.resolve_right hu))).2
      change turnedPower δ u (2⁻¹ * ((2 : ℤ) : ℂ)) = turnedPower δ u 2⁻¹ ^ (2 : ℤ) at this
      rw [show (2 : ℂ)⁻¹ * ((2 : ℤ) : ℂ) = ((1 : ℤ) : ℂ) by norm_num, turnedPower_intCast, zpow_one] at this
      exact_mod_cast this.symm
  · exact fun u p h hu => .inl (h.2.resolve_right hu)
  · exact fun u _ => rfl
  · intro u p k h hk
    refine ⟨half, h.elim .inl fun ⟨hu, j, hj⟩ => ?_⟩
    have := (L.root_of_half (-1) p k (.inr ⟨by norm_num, j, hj⟩) hk).2
    rcases this with h | h
    · exact absurd h (by simp [Complex.slitPlane])
    · exact absurd h (by norm_num)
  · intro u h
    obtain ⟨-, him, hre⟩ := h
    simp only [Complex.zero_re] at hre
    have hz : u.arg = 0 := by
      rw [show u = ((u.re : ℝ) : ℂ) from Complex.ext rfl him]; exact Complex.arg_ofReal_of_nonneg hre.le
    have hu : u ≠ 0 := fun h => by simp [h] at hre
    exact ⟨⟨half, .inl (mul_turn_mem_slitPlane hu (by rw [hz]; linarith) (by rw [hz]; linarith))⟩, hu⟩
  · exact ⟨half, .inr rfl⟩
  · exact fun _ => trivial
  · exact fun _ => trivial

/-- `InterpretationLaws.turned` for the angles that `holdsWithPrincipalValuesWithHeads_of_turned` asks for. -/
theorem InterpretationLaws.turned_of_pos (E : HeadInterpretation ℂ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    InterpretationLaws (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) :=
  InterpretationLaws.turned E (by linarith [Real.pi_pos]) (by linarith [Real.pi_gt_three])

end OSR.FractionalPower

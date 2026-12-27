module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
import Mathlib.Tactic.Linter.Style

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_real_integer_exponents : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℝ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination -Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℝ, Real.cosh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Real.cosh_two_mul]; linear_combination Real.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℝ, Real.sinh (env "d" + env "e" * w) = 2 * Real.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Real.sinh_two_mul]
  have hfac : ∀ w : ℝ, env "f" + env "g" * Real.cosh (env "d" + env "e" * w) = 2 * env "g" * (Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Real.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Real.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Real.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Real.cosh_pos _).ne')]; ring)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega)
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_complex_integer_exponents : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hn0 : kn < 0 := by
    have h := hc (.gt (.int 0) (.var "n")) (by simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h
    simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1, ?_⟩
    intro hk h0
    first
      | (exact (hw.2 (by omega)) (by rw [h0]; simp))
      | (exact (hw.2 (by omega)) (by rw [show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from h0]; simp))
      | (apply hw.2 (by omega); rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [hs1]
         rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
         rcases h0 with h0 | h0
         · rw [h0]; ring
         · rw [h0]; ring)
      | (apply hw.1.2 (by omega); rw [show (env "d" + env "e" * w) = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) by ring, show (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) = 0 from (by
           rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff, Complex.sinh_eq_zero] at h0
           rcases h0 with h0 | h0
           · exact h0
           · exact absurd h0 (Complex.cosh_pos _).ne')]; ring)
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega)
  · simp only [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, i2, im1, hk_n, n2, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac]
    have hne := ht.2 hn0
    rw [hfac] at hne
    have hc0 : Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := fun h => hne (by rw [h]; ring)
    rw [mul_zpow, mul_zpow, mul_zpow, show (2 : ℤ) * kn = kn + kn by ring, zpow_add₀ hc0]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 6.7.7 #24: a half-angle formula, with an integer power. -/
theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.conditions
      rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.result
      rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  simp only [hs] at hb2 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2) k) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have e2 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨⟨hb1, Filter.Eventually.of_forall fun _ => fc.cosh_def _,
    hb2.mono fun x h => e2 ▸ K.int_defined _ _ (hC x h).2⟩,
    fun Φ h1 => ⟨⟨K.int_defined _ _ two_ne_zero, K.int_defined _ _ hg⟩, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [e2]
  simp only [K.pow_int]
  rw [mul_zpow, mul_zpow, zpow_mul, zpow_ofNat]
  ring

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_real : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .real :=
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts : rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule026ExpTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

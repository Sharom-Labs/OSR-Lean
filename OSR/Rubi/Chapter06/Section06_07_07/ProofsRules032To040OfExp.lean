module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_07.StatedRules001To040
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombinationFunctions
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.SymbolicDerivative.IntervalBounds
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerValues
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SampleValues
import OSR.Toolkit.TrinomialSupport

@[expose] public section
noncomputable section

/-! # Rubi section 6.7.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

noncomputable def Section06_07_07.sampleWithDPiI (s : String) : ℂ := if s = "d" then (Real.pi : ℂ)*Complex.I else 0

/-- Both source exponents are zero, while the evaluated residual still needs a defined tangent. -/
theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_not_holds_complex_integer_exponents : ¬ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.Holds .complex := by
  apply not_reductionHolds_of_residual_integrand_undefined Section06_07_07.sampleWithDPiI (0:ℂ)
  · norm_num [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting,Condition.Holds, Defined, eval, FieldInterpretation.complex,Section06_07_07.sampleWithDPiI]
  · apply Eventually.of_forall
    intro w
    norm_num [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting,Defined,eval,FieldInterpretation.complex,Section06_07_07.sampleWithDPiI]
  · refine ⟨rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.integrals[0]!, by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting], ?_⟩
    norm_num [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting,Defined,eval,FieldInterpretation.complex,Section06_07_07.sampleWithDPiI]
    convert Toolkit.complex_cosh_half_pi_mul_I using 2
    ring

end

section
open OSR OSR.Calculus Filter Topology

def Section06_07_07.conditionNIsNonzeroOrEIsZero : Condition :=
  .or (.ne (.var "n") (.int 0)) (.eq (.var "e") (.int 0))

def Section06_07_07.conditionNIsNonzeroOrCoshHalfDIsNonzero : Condition :=
  .or (.ne (.var "n") (.int 0)) (.ne (.app1 .cosh (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) ) (.int 0))

def rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate : CalculusRule := { rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting with
  id := rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.conditions ++ [Section06_07_07.conditionNIsNonzeroOrEIsZero,Section06_07_07.conditionNIsNonzeroOrCoshHalfDIsNonzero] }

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_complex_integer_exponents : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.conditions rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, hk_m] at h
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate,rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmn : km = -kn := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate,rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    have : ((km + kn : ℤ) : ℂ) = 0 := by push_cast; linear_combination h
    have : km + kn = 0 := by exact_mod_cast this
    omega
  have hv : ∀ w : ℂ, env "d" + env "e" * w = 2 * (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := fun w => by ring
  have hc1 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 - 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination -Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hc2 : ∀ w : ℂ, Complex.cosh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) ^ 2 + 1 := by
    intro w; rw [hv, Complex.cosh_two_mul]; linear_combination Complex.cosh_sq_sub_sinh_sq (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)
  have hs1 : ∀ w : ℂ, Complex.sinh (env "d" + env "e" * w) = 2 * Complex.sinh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) := by
    intro w; rw [hv, Complex.sinh_two_mul]
  have hfac : ∀ w : ℂ, env "f" + env "g" * Complex.cosh (env "d" + env "e" * w) = 2 * env "g" * (Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹) * Complex.cosh (env "d" * 2⁻¹ + env "e" * w * 2⁻¹)) := by
    intro w; rw [hfg, hc1]; ring
  have ga := hc _ (show Section06_07_07.conditionNIsNonzeroOrEIsZero ∈ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.conditions by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate])
  have gb := hc _ (show Section06_07_07.conditionNIsNonzeroOrCoshHalfDIsNonzero ∈ rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.conditions by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate])
  norm_num [Section06_07_07.conditionNIsNonzeroOrEIsZero,Section06_07_07.conditionNIsNonzeroOrCoshHalfDIsNonzero,Condition.Holds,Defined,eval,FieldInterpretation.complex,im1] at ga gb
  have poleFree (w:ℂ) (hm : km<0 → Complex.sinh (env "d"+env "e"*w)≠0)
      (hn : kn<0 → env "f"+env "g"*Complex.cosh (env "d"+env "e"*w)≠0) :
      Complex.cosh (env "d"*2⁻¹+env "e"*w*2⁻¹)≠0 := by
    intro hz
    rcases lt_trichotomy kn 0 with h | h | h
    · apply hn h
      rw [hfac, hz]; ring
    · have hzero : env "n"=0 := by simp [hkn,h]
      have hE := ga.resolve_left (by simp [hzero])
      have hC := gb.resolve_left (by simp [hzero])
      simp [hE] at hz
      exact hC (by simpa only [one_div] using hz)
    · apply hm (by omega)
      rw [hs1,hz]; ring
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
      simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.complex, im1, hk_n, hk_m, hq] at hw ⊢
    have hc0 := poleFree w hw.1.2 hw.2
    refine ⟨hw.1.1,hc0,?_⟩
    intro hk h0
    rw [Complex.tanh_eq_sinh_div_cosh, div_eq_zero_iff] at h0
    have hz := h0.resolve_right hc0
    apply hw.1.2 hk
    rw [hs1,hz]; ring
  · filter_upwards [hF] with w hw
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_n, hk_m] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    exact hw.2 (by omega) (by ring)
  · simp only [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, im1, hk_n, hk_m, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    have hc0 := poleFree t ht.1.2 ht.2
    rw [hfac, hs1]
    subst hmn
    rw [Complex.tanh_eq_sinh_div_cosh]
    generalize Complex.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = s at *
    generalize Complex.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = c at *
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      rcases eq_or_ne kn 0 with h | h
      · subst h; simp
      · simp [zero_zpow _ (neg_ne_zero.2 h)]
    · simp only [mul_zpow, div_zpow, zpow_neg]
      field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_real_integer_exponents : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, hk_n] at h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n2 : intValue? (2 * env "n") = some (2 * kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hfg : env "f" = env "g" := by
    have h := hc (.eq (.app2 .add (.var "f") (.app2 .mul (.int (-1)) (.var "g"))) (.int 0)) (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval] at h; linear_combination h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hmn : km = -kn := by
    have h := hc (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)) (by simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting])
    simp [Condition.Holds, Defined, eval, hkm, hkn] at h
    have : ((km + kn : ℤ) : ℝ) = 0 := by push_cast; linear_combination h
    have : km + kn = 0 := by exact_mod_cast this
    omega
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
  · simp only [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    rcases hq : intValue? (env "c" * (env "a" + env "b" * w)) with _ | q <;>
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n2, hk_m, hq] at hw ⊢
    rw [hfac] at hw
    refine ⟨hw.1.1, ?_⟩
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
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2, hk_m] at hw ⊢
    intro hk hg
    rw [hfac, hg] at hw
    first | exact hw.2 (by omega) (by ring) | (simp at hw; omega)
  · simp only [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    rcases hq : intValue? (env "c" * (env "a" + env "b" * t)) with _ | q <;>
    simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n2, hk_m, hq] at ht hΦ ⊢
    refine (hΦ.const_mul _).congr_deriv ?_
    rw [hfac, hs1]
    subst hmn
    rw [Real.tanh_eq_sinh_div_cosh]
    have hc0 : Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) ≠ 0 := (Real.cosh_pos _).ne'
    generalize Real.sinh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = s at *
    generalize Real.cosh (env "d" * 2⁻¹ + env "e" * t * 2⁻¹) = c at *
    rcases eq_or_ne s 0 with hs | hs
    · subst hs
      rcases eq_or_ne kn 0 with h | h
      · subst h; simp
      · simp [zero_zpow _ (neg_ne_zero.2 h)]
    · simp only [mul_zpow, div_zpow, zpow_neg]
      field_simp

end

section
open OSR OSR.Calculus Filter Topology

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_real_integer_exponents : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.Holds .real := by
  intro env guards t source
  apply rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_real_integer_exponents env _ t source
  exact fun g hg => guards g (List.mem_append_left _ hg)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
attribute [-simp] _root_.OSR.FractionalPower.toInt?_ofNat _root_.OSR.FractionalPower.toInt?_neg_ofNat _root_.OSR.FractionalPower.toInt?_one _root_.OSR.FractionalPower.toInt?_neg_one _root_.OSR.FractionalPower.toInt?_zero _root_.OSR.Toolkit.real_toInt?_neg_one _root_.OSR.Toolkit.real_toInt?_two _root_.OSR.Toolkit.real_toInt?_neg_two
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_real_with_heads_integer_exponents_aux :
    ReductionHolds FieldInterpretation.real "x" rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.conditions rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.body rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.result rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.integrals := by
  intro env hc t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;> simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, Defined, eval, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real]
  · simp only [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.integrals.map (·.1)) Φ "x" w) rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.result) =
        fun w => eval FieldInterpretation.real env (.app2 .mul (.int 2) (.var "i")) * Φ "I1" w + eval FieldInterpretation.real env (.int 1) * Φ "I2" w := by
      funext w; simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, eval, Toolkit.toInt_real_zero FieldInterpretation.real, Toolkit.toInt_one FieldInterpretation.real, Toolkit.toInt_real_two FieldInterpretation.real, Toolkit.toInt_three FieldInterpretation.real, Toolkit.toInt_four FieldInterpretation.real, Toolkit.toInt_real_neg_one FieldInterpretation.real, Toolkit.toInt_neg_two FieldInterpretation.real, Toolkit.toInt_neg_three FieldInterpretation.real, Toolkit.toInt_neg_four FieldInterpretation.real, FieldInterpretation.real, RealFunctions.sec, RealFunctions.csc, RealFunctions.coth, RealFunctions.sech, RealFunctions.csch, Real.tanh_eq_sinh_div_cosh, Real.cot_eq_cos_div_sin, Real.tan_eq_sin_div_cos]
    first | ring1 | (field_simp; ring1) | (field_simp; done) | simp

theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_real_integer_exponents : rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.Holds .real := rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_real_with_heads_integer_exponents_aux

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_complex_integer_exponents : rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.Holds .complex := by
  change ReductionHolds FieldInterpretation.complex "x" rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.conditions
    rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.body rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.result rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.integrals
  intro env _ t hF
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with w hw <;>
      simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, Defined, FieldInterpretation.complex] at hw ⊢ <;> tauto
  · exact Eventually.of_forall fun w => by simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, Defined]
  · simp only [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have heval : (fun w => eval FieldInterpretation.complex
        (assignmentWithIntegralValues env (rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.integrals.map (·.1)) Φ "x" w) rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.result) =
        fun w => (2 * env "i") * Φ "I1" w + Φ "I2" w := by
      funext w
      simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, eval, assignmentWithIntegralValues]
    rw [heval]
    apply ((h1.const_mul _).add h2).congr_deriv
    simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, eval]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #33: splitting into two integrals. -/
theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.conditions
      rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.body rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.result
      rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hb1 hb2 hb3 hb4 h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * ch1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_real : rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.HoldsForAllExponents .real :=
  rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_complex : rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule035ExpTimesLinearInSinhOverLinearInCoshExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.conditions
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.result
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_real : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .real :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

/-- 6.7.7 #30: a half-angle formula, with integer powers. -/
theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.conditions
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.body rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.result
      rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate, rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, -, hb3⟩, -, hb2⟩ := hF
  obtain ⟨he1, ⟨k, hk⟩, -, he2, -⟩ := hcs
  have hk := (I.toInt?_eq _ _).1 hk
  subst hk
  have hn : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination he2
  subst hn
  have hs (x : 𝕜) : f + g * I.fn .cosh (d + e * x) = 2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2 := by
    have h1 := (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).1
    have h2 := fc.hsq (d * 2⁻¹ + e * x * 2⁻¹)
    rw [h1]
    linear_combination he1 - 2 * g * h2
  have hS (x : 𝕜) : I.fn .sinh (d + e * x) =
      2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) :=
    (fc.cosh_two_mul_and_sinh_two_mul (d + e * x) (d * 2⁻¹ + e * x * 2⁻¹) (by field_simp)).2
  simp only [hs, hS] at hb2 hb3 ⊢
  have hC (x : 𝕜) (h : P.powDefined (2 * g * I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ^ 2)
    ((-k : ℤ) : 𝕜)) :
      g ≠ 0 ∧ I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    constructor <;> intro h1 <;> simp [h1] at h0
  have hT (x : 𝕜) (h : P.powDefined (2 * I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) *
      I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹)) k) : I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) ≠ 0 := by
    have h0 := K.ne_zero _ _ h
    intro h1
    simp [h1] at h0
  obtain ⟨hg, hC0⟩ := hC t hb2.self_of_nhds
  have hS0 := hT t hb3.self_of_nhds
  refine ⟨⟨hb1, hb2.mono fun x h => fc.tanh_of _ (hC x h).2, (hb2.and hb3).mono fun x h =>
    K.int_defined _ _ ?_⟩, fun Φ h1 => ⟨K.int_defined _ _ hg, ?_⟩⟩
  · rw [fc.tanh_eq]
    exact mul_ne_zero (hT x h.2) (inv_ne_zero (hC x h.1).2)
  refine (h1.const_mul _).congr_deriv ?_
  simp only [K.pow_int, fc.tanh_eq, mul_zpow, zpow_neg, inv_zpow]
  rw [← zpow_natCast, zpow_comm]
  field_simp
  simp only [zpow_natCast]
  field_simp

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_real : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_off_all_cuts : rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi06_07_07Rule032ExpTimesSinhPowerTimesPowerOfLinearInCoshRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.7.7 #32: splitting into two integrals. -/
theorem rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.conditions
      rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.body rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.result
      rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.integrals := by
  intro env hcs t hF
  simp [rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "f" = f, env "g" = g, env "h" = h, env "i" = i at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add h2).congr_deriv ?_
  clear hba hbb hbc hbd h1 h2
  generalize P.pow F (c * (a + b * t)) = W1 at *
  have hsc1 := fc.hsq (d + e * t)
  generalize I.fn UnaryOperation.sinh (d + e * t) = sh1 at *
  generalize I.fn UnaryOperation.cosh (d + e * t) = ch1 at *
  generalize hz4 : f + g * sh1 = z4 at *
  field_simp
  subst hz4
  grind

theorem rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_real : rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.HoldsForAllExponents .real :=
  rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_complex : rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
  rubi06_07_07Rule034ExpTimesLinearInCoshOverLinearInSinhExpansion_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction` where the denominators of the result are not zero. -/
def rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate : CalculusRule := {rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction with
  id := rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.conditions rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.body
        rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.result rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate, rubi06_07_07Rule039XPowerTimesExpTimesSinhReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, L.cosh_defined _⟩, ⟨hp1.1, H9⟩, L.sinh_defined _⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      mul_ne_zero (H1) (H7)⟩, H9⟩, L.sinh_defined _⟩, mul_ne_zero (H1) (H7)⟩, hb1,
      mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.fn .sinh (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.fn .cosh (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate_holds_real : rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate_holds_complex : rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi06_07_07Rule039XPowerTimesExpTimesSinhReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

/-- `rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction` where the denominators of the result are not zero. -/
def rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate : CalculusRule := {rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction with
  id := rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction.id ++ "Nondegenerate"
  conditions := rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction.conditions ++ [.ne (.app2 .add (.var "m") (.int 1)) (.int 0)]}

theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.conditions rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.body
        rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.result rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate, rubi06_07_07Rule040XPowerTimesExpTimesCoshReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "f" = f, env "m" = m, env "F" = F, env "c" = c, env "a" = a, env "b" = b,
      env "d" = d, env "e" = e at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : b * c ≠ 0 := by
    rw [show b * c = b * c by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (a * c) (b * c) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  refine ⟨⟨⟨⟨hp1.1, H9⟩, L.sinh_defined _⟩, ⟨hp1.1, H9⟩, L.cosh_defined _⟩, ⟨⟨⟨⟨⟨⟨hp1.1,
      mul_ne_zero (H1) (H7)⟩, H9⟩, L.cosh_defined _⟩, mul_ne_zero (H1) (H7)⟩, hb1,
      mul_ne_zero (H1) (H7)⟩, fun h => absurd h (by decide), ⟨⟨⟨fun h => absurd h (by decide),
      fun h => absurd h (by decide)⟩, fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow F (c * (a + b * x)) = X2 at *
  generalize I.fn .cosh (d + e * x) = X3 at *
  generalize I.ln F = X4 at *
  generalize I.fn .sinh (d + e * x) = X5 at *
  generalize eD1 : m + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate_holds_real : rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.HoldsForAllExponents .real :=
    rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate_holds_complex : rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["c"] (by decide) <|
    rubi06_07_07Rule040XPowerTimesExpTimesCoshReductionNondegenerate_holds_of_laws InterpretationLaws.complex (.complex .none)

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws [CharZero 𝕜] (L : InverseFunctionLawsNearPoint I P) :
    ReductionHoldsForAllExponents I P "x" rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.conditions rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.body rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.result rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "F" = F, env "c" = c, env "a" = a, env "b" = b, env "d" = d, env "e" = e,
      env "m" = m, env "f" = f, env "g" = g, env "n" = n at *
  obtain ⟨hf, ⟨k, rfl⟩, -, hn, -, -, -, -, -, hg, -⟩ := hc
  obtain ⟨⟨h1, -, h2⟩, -, h3⟩ := hF
  obtain rfl : n = ((-k : ℤ) : 𝕜) := by push_cast; linear_combination hn
  obtain rfl : f = -g := by linear_combination hf
  have hy : d + e * x = d * 2⁻¹ + e * x * 2⁻¹ + (d * 2⁻¹ + e * x * 2⁻¹) := by ring
  have hs2 := L.sinh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have hc2 := L.cosh_add (d * 2⁻¹ + e * x * 2⁻¹) (d * 2⁻¹ + e * x * 2⁻¹)
  have h4 := L.fn.hsq (d * 2⁻¹ + e * x * 2⁻¹)
  rw [← hy] at hs2 hc2
  have hv := L.pow.ne_zero _ _ h2
  have hw := L.pow.ne_zero _ _ h3
  have hcoth := L.fn.coth_of (d * 2⁻¹ + e * x * 2⁻¹)
  rw [L.fn.coth_eq]
  generalize I.fn .sinh (d * 2⁻¹ + e * x * 2⁻¹) = s at *
  generalize I.fn .cosh (d * 2⁻¹ + e * x * 2⁻¹) = c' at *
  have e1 : -g + g * I.fn .cosh (d + e * x) = 2 * g * s ^ 2 := by
    rw [hc2]; linear_combination g * h4
  have e2 : I.fn .sinh (d + e * x) = 2 * s * c' := by rw [hs2]; ring
  rw [e1] at hw ⊢
  rw [e2] at hv ⊢
  have hs : s ≠ 0 := fun h => hv (by rw [h]; ring)
  have hc' : c' ≠ 0 := fun h => hv (by rw [h]; ring)
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k (mul_ne_zero hc' (inv_ne_zero hs)) rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := ((-k : ℤ) : 𝕜)) (-k) hg rfl rfl
  have p3 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k hv rfl rfl
  have p4 := L.pow_eq_of_zpow_eq (e := ((-k : ℤ) : 𝕜)) (-k) hw rfl rfl
  rw [p1.2, p2.2, p3.2, p4.2]
  refine ⟨⟨h1, hcoth hs, p1.1⟩, p2.1, ?_⟩
  have e3 : (2 * s * c') ^ k * (2 * g * s ^ 2) ^ (-k) = g ^ (-k) * (c' * s⁻¹) ^ k := by
    rw [zpow_neg, zpow_neg, ← inv_zpow, ← inv_zpow, ← mul_zpow, ← mul_zpow]
    congr 1
    field_simp
  linear_combination -P.pow F (c * (a + b * x)) * e3

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_real : rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsForAllExponents .real := rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws InverseFunctionLawsNearPoint.real

theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_off_all_cuts : rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting.HoldsOffAllCuts .complex := rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_holds_of_laws InverseFunctionLawsNearPoint.complex

end

end OSR.Rubi

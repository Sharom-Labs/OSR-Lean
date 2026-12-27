module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 6.1.12: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_real_integer_exponents : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℝ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Real.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.real, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Real.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Real.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_complex_integer_exponents : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals
  intro env hc t hF
  have im1 : intValue? (-1 : ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m] at h
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at h
  have hkm : env "m" = (km : ℂ) := (intValue?_eq_some_iff _ _).1 hk_m
  have hkn : env "n" = (kn : ℂ) := (intValue?_eq_some_iff _ _).1 hk_n
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have mn : intValue? (env "m" + env "n") = some (km + kn) := (intValue?_eq_some_iff _ _).2 (by rw [hkm, hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hm1 : km < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.complex] at h
    first | exact_mod_cast h | exact_mod_cast h.2.2 | exact_mod_cast h.2
  have hpt : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body → env "e" * w ≠ 0 := by
    intro w hw; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n] at hw
    have hneg : km < 0 := by omega
    simp only [ne_eq, mul_eq_zero, not_or]; tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hw ⊢
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    tauto
  · filter_upwards [hF] with w hw
    have h0 := hpt w hw
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, im1] at hw ⊢
    have hm : env "m" + 1 ≠ 0 := by rw [hkm]; norm_cast; omega
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have hEk : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
    first | tauto | simp_all
  · simp only [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have h0 := hpt t hF.self_of_nhds
    have he : env "e" ≠ 0 := fun h => h0 (by rw [h, zero_mul])
    have ht0 : t ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, mn] at hΦ
    have hlin : HasDerivAt (fun v : ℂ => env "e" * v) (env "e") t := by
      simpa using (hasDerivAt_id t).const_mul (env "e")
    have hX := (hasDerivAt_zpow (km + 1) (env "e" * t) (Or.inl h0)).comp t hlin
    have hu := ((hasDerivAt_zpow kn t (Or.inr hn0.le)).const_mul (env "d")).const_add (env "c")
    have hS := (Complex.hasDerivAt_cosh _).comp t hu
    have hF0 := ((hX.mul hS).mul_const (env "e" * (env "m" + 1))⁻¹).add
      (hΦ.const_mul (-(env "d" * env "n") * (env "e" ^ kn * (env "m" + 1))⁻¹))
    convert hF0 using 1
    · funext v; simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.complex, hk_m, hk_n, m1, mn, im1, Function.comp_def]; try ring
    · simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, eval, FieldInterpretation.complex, hk_m, hk_n, Function.comp_def]
      rw [hkm, hkn]
      have hm : (km : ℂ) + 1 ≠ 0 := by norm_cast; omega
      have hP : (env "e" * t) ^ km ≠ 0 := zpow_ne_zero _ h0
      rw [show (env "e" * t) ^ (km + kn) = (env "e" * t) ^ km * (env "e" ^ kn * t ^ kn) by rw [zpow_add₀ h0, mul_zpow (env "e") t kn]]
      rw [show (env "e" * t) ^ (km + 1) = (env "e" * t) ^ km * (env "e" * t) from zpow_add_one₀ h0 _]
      rw [zpow_sub_one₀ ht0]
      push_cast
      generalize (env "e" * t) ^ km = P at *
      generalize Complex.cosh (env "c" + env "d" * t ^ kn) = S
      generalize Complex.sinh (env "c" + env "d" * t ^ kn) = C
      have hE : env "e" ^ kn ≠ 0 := zpow_ne_zero _ he
      have hT : t ^ kn ≠ 0 := zpow_ne_zero _ ht0
      field_simp
      ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 6.1.12 #28: rewriting as another integral. -/
theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.conditions
      rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.body rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.result
      rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.integrals := by
  intro env hcs t hF
  simp [rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hi1, ho1, hl1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hb1.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hb10
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + 1) :=
    hb1.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + n) :=
    (hb1.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hb2.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hdh1 : ∀ᶠ x in 𝓝 t, I.fnDefined UnaryOperation.sinh (c + d * P.pow x n) :=
    Filter.Eventually.of_forall fun _ => fc.sinh_def _
  have hg1 : ¬e = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬P.pow (e) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (hasDerivAt_fun_comp (f := fun v => c + d * P.pow v n) (fc.cosh _)
    (((K.hasDerivAt_comp_div (f := fun v => v) hb2.self_of_nhds (hasDerivAt_id' t)).const_mul
    _).const_add _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e * t) (m + 1) = P.pow (e * t) m * (e * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hb10 _ _ 1 (by push_cast; ring)
  have hb1w := al.ne_zero _ _ hb1.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (e * t) (m + n) = P.pow (e * t) m * P.pow (e * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hb1.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1, hp2]
  simp only [hmp]
  clear hb1 hb2 hb3 hbi hd1 hd2 h1 hp1 hp2
  have hsc0 := fc.hsq (c + d * P.pow t n)
  generalize I.fn UnaryOperation.sinh (c + d * P.pow t n) = sh1 at *
  generalize I.fn UnaryOperation.cosh (c + d * P.pow t n) = ch1 at *
  generalize P.pow (e * t) (m + 1) = W1 at *
  generalize P.pow (e * t) (m + n) = W2 at *
  generalize P.pow (e * t) m = W3 at *
  generalize P.pow t n = W4 at *
  generalize P.pow e n = W5 at *
  have hb1_e : e ≠ 0 := by
    rintro rfl
    simp at hb10
  have hb1_t : t ≠ 0 := by
    rintro rfl
    simp at hb10
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_real : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .real :=
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real PowerAlgebraLaws.real
    StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_complex : rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule030XPowerTimesCoshOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    PowerAlgebraLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

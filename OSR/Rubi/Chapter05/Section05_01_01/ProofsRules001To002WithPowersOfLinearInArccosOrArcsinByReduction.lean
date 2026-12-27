module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_01.StatedRules001To006
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseSine

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_real_integer_exponents : rubi05_01_01Rule001PowerOfLinearInArcsinReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_01_01Rule001PowerOfLinearInArcsinReduction.conditions rubi05_01_01Rule001PowerOfLinearInArcsinReduction.body rubi05_01_01Rule001PowerOfLinearInArcsinReduction.result rubi05_01_01Rule001PowerOfLinearInArcsinReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  have hpt : ∀ z, Defined FieldInterpretation.real (Function.update env "x" z) rubi05_01_01Rule001PowerOfLinearInArcsinReduction.body → -1 ≤ env "c" * z ∧ env "c" * z ≤ 1 := by
    intro z hz; simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, Defined, eval, FieldInterpretation.real, hk_n] at hz; tauto
  have hstr : ∀ᶠ w in 𝓝 t, -1 < env "c" * w ∧ env "c" * w < 1 :=
    hF.eventually_nhds.mono fun w hw => Toolkit.mem_open_interval_of_eventually_closed (hw.mono fun z hz => hpt z hz)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hstr] with w hw hs
    simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    have hsq : 0 < 1 + -(env "c" ^ 2 * w ^ 2) := by nlinarith [mul_pos (sub_pos.2 hs.2) (by linarith [hs.1] : (0:ℝ) < 1 + env "c" * w)]
    have hsq' : ¬√(1 + -(env "c" ^ 2 * w ^ 2)) = 0 := (Real.sqrt_pos.2 hsq).ne'
    have hle : env "c" ^ 2 * w ^ 2 ≤ 1 := by linarith
    have k1 : ¬ kn < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    tauto
  · simp only [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at ht hΦ ⊢
    have hs0 := hstr.self_of_nhds
    have hR : √(1 + -(env "c" ^ 2 * t ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.2 hs0.2) (by linarith [hs0.1] : (0:ℝ) < 1 + env "c" * t)])).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arcsin (ne_of_gt hs0.1) (ne_of_lt hs0.2)).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hP := (hasDerivAt_id t).mul hAn
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [show (1 : ℝ) - (env "c" * t) ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2) by ring]
    simp only [Function.comp_def, id, one_mul, add_sub_cancel_right]
    rw [hkn]
    push_cast
    field_simp
    ring

theorem rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_real_integer_exponents : rubi05_01_01Rule002PowerOfLinearInArccosReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi05_01_01Rule002PowerOfLinearInArccosReduction.conditions rubi05_01_01Rule002PowerOfLinearInArccosReduction.body rubi05_01_01Rule002PowerOfLinearInArccosReduction.result rubi05_01_01Rule002PowerOfLinearInArccosReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  have hpt : ∀ z, Defined FieldInterpretation.real (Function.update env "x" z) rubi05_01_01Rule002PowerOfLinearInArccosReduction.body → -1 ≤ env "c" * z ∧ env "c" * z ≤ 1 := by
    intro z hz; simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, Defined, eval, FieldInterpretation.real, hk_n] at hz; tauto
  have hstr : ∀ᶠ w in 𝓝 t, -1 < env "c" * w ∧ env "c" * w < 1 :=
    hF.eventually_nhds.mono fun w hw => Toolkit.mem_open_interval_of_eventually_closed (hw.mono fun z hz => hpt z hz)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi05_01_01Rule002PowerOfLinearInArccosReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hstr] with w hw hs
    simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    have hsq : 0 < 1 + -(env "c" ^ 2 * w ^ 2) := by nlinarith [mul_pos (sub_pos.2 hs.2) (by linarith [hs.1] : (0:ℝ) < 1 + env "c" * w)]
    have hsq' : ¬√(1 + -(env "c" ^ 2 * w ^ 2)) = 0 := (Real.sqrt_pos.2 hsq).ne'
    have hle : env "c" ^ 2 * w ^ 2 ≤ 1 := by linarith
    have k1 : ¬ kn < 1 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at hw ⊢
    tauto
  · simp only [rubi05_01_01Rule002PowerOfLinearInArccosReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1''] at ht hΦ ⊢
    have hs0 := hstr.self_of_nhds
    have hR : √(1 + -(env "c" ^ 2 * t ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by nlinarith [mul_pos (sub_pos.2 hs0.2) (by linarith [hs0.1] : (0:ℝ) < 1 + env "c" * t)])).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arccos (ne_of_gt hs0.1) (ne_of_lt hs0.2)).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hP := (hasDerivAt_id t).mul hAn
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [show (1 : ℝ) - (env "c" * t) ^ 2 = 1 + -(env "c" ^ 2 * t ^ 2) by ring]
    simp only [Function.comp_def, id, one_mul, add_sub_cancel_right]
    rw [hkn]
    push_cast
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.1.1 #1: lowering `n` by 1. -/
theorem rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule001PowerOfLinearInArcsinReduction.conditions
      rubi05_01_01Rule001PowerOfLinearInArcsinReduction.body rubi05_01_01Rule001PowerOfLinearInArcsinReduction.result
      rubi05_01_01Rule001PowerOfLinearInArcsinReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_01Rule001PowerOfLinearInArcsinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have ho1 := hcs
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2))) hba (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsin (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arcsin (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsin (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsin (c * t)) n / (a + b * I.fn UnaryOperation.arcsin (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsin (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsin (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_real : rubi05_01_01Rule001PowerOfLinearInArcsinReduction.HoldsForAllExponents .real :=
  rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_complex : rubi05_01_01Rule001PowerOfLinearInArcsinReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule001PowerOfLinearInArcsinReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

omit [CharZero 𝕜] in
/-- 5.1.1 #2: lowering `n` by 1. -/
theorem rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_01_01Rule002PowerOfLinearInArccosReduction.conditions
      rubi05_01_01Rule002PowerOfLinearInArccosReduction.body rubi05_01_01Rule002PowerOfLinearInArccosReduction.result
      rubi05_01_01Rule002PowerOfLinearInArccosReduction.integrals := by
  intro env hcs t hF
  simp [rubi05_01_01Rule002PowerOfLinearInArccosReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have ho1 := hcs
  have ho1n := oc.ne _ _ ho1
  have hban := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun x => 1 + (-(c ^ 2 * x ^ 2)))
    (hba.mono fun x h => (ic.arccos_iff _).1 h) (fun x => by ring)
  have hbar2 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (-(c ^ 2 * x ^ 2))) 2 := hban.1
  have hbas2 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (-(c ^ 2 * x ^ 2))) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) :=
    hban.2.mono fun _ h => Or.inl h
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbar22 := ic.root_sq _ hbar2.self_of_nhds
  have hbas2u0 := ic.radicand_ne_zero_of_root_ne_zero hbar2.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds)
  have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccos (c * x)) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + -(c ^ 2 * x ^ 2)) 2 = 0 ∨ P.powDefined
    (I.root (1 + (-(c ^ 2 * x ^ 2))) 2) (-1) := by
    filter_upwards [hba, hbb, hbar2, hbas2] with x hba hbb hbar2 hbas2
    have hbb0 := K.ne_zero _ _ hbb
    have hbas20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbas2
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * I.fn UnaryOperation.arccos (c * v)) hbb.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arccos (r := 1 + (-(c ^ 2 * t ^ 2))) hba.self_of_nhds
    hbas20 (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccos (c * t)) n / (a + b * I.fn UnaryOperation.arccos (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  simp only [hp1]
  clear hba hbb hbar2 hbas2 hd1 h1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccos (c * t)) n = W2 at *
  generalize I.root (1 + (-(c ^ 2 * t ^ 2))) 2 = z1 at *
  generalize I.fn UnaryOperation.arccos (c * t) = z2 at *
  generalize hz2 : a + b * z2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_real : rubi05_01_01Rule002PowerOfLinearInArccosReduction.HoldsForAllExponents .real :=
  rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_complex : rubi05_01_01Rule002PowerOfLinearInArccosReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi05_01_01Rule002PowerOfLinearInArccosReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

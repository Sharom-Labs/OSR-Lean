module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_02.StatedRules001To007
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.ComplexArccosh
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.InverseHyperbolicCosine

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_real_integer_exponents : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.conditions rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.result rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.integrals
  intro env hc t hF
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hk_n : intValue? (env "n") with _ | kn
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_n] at h
  have hkn : env "n" = (kn : ℝ) := (intValue?_eq_some_iff _ _).1 hk_n
  have n1 : intValue? (env "n" + -1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1' : intValue? (env "n" + -1 * 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have n1'' : intValue? (env "n" - 1) = some (kn - 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkn]; push_cast; ring)
  have hn0 : 0 < kn := by
    have h := hc (.gt (.var "n") (.int 0)) (by simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkn] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  rcases hk_m : intValue? (env "m") with _ | km
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_m] at h
  have hkm : env "m" = (km : ℝ) := (intValue?_eq_some_iff _ _).1 hk_m
  have m1 : intValue? (env "m" + 1) = some (km + 1) := (intValue?_eq_some_iff _ _).2 (by rw [hkm]; push_cast; ring)
  have hm0 : 0 < km := by
    have h := hc (.gt (.var "m") (.int 0)) (by simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction])
    simp only [Condition.Holds, Defined, eval, true_and] at h
    rw [hkm] at h; simp [FieldInterpretation.real] at h; exact_mod_cast h
  have hpt : ∀ z, Defined FieldInterpretation.real (Function.update env "x" z) rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body → 1 ≤ env "c" * z := by
    intro z hz; simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, hk_n, hk_m, m1] at hz; tauto
  have hstr : ∀ᶠ w in 𝓝 t, 1 < env "c" * w :=
    hF.eventually_nhds.mono fun w hw => Toolkit.one_lt_mul_of_eventually_one_le (hw.mono fun z hz => hpt z hz)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF, hstr] with w hw hs
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hq1 : ¬√(1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hq2 : ¬√(-1 + env "c" * w) = 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hle : 0 ≤ 1 + env "c" * w := by linarith
    have hle' : 1 ≤ env "c" * w := hs.le
    have k1 : ¬ kn < 1 := by omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · filter_upwards [hF] with w hw
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at hw ⊢
    have hm1 : ¬ env "m" + 1 = 0 := by rw [hkm]; norm_cast; omega
    have k2 : ¬ km + 1 < 0 := by omega
    tauto
  · simp only [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have ht := hF.self_of_nhds
    simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, i2, im1, hk_n, n1, n1', n1'', hk_m, m1] at ht hΦ ⊢
    have hs0 := hstr.self_of_nhds
    have hR1 : √(1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hR2 : √(-1 + env "c" * t) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have hlin : HasDerivAt (fun v : ℝ => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id t).const_mul (env "c")
    have hF' := (Real.hasDerivAt_arcosh (Set.mem_Ioi.2 hs0)).comp t hlin
    have hA := (hF'.const_mul (env "b")).const_add (env "a")
    have hAn := (hasDerivAt_zpow kn _ (Or.inr hn0.le)).comp t hA
    have hX := hasDerivAt_zpow (km + 1) t (Or.inr (by omega))
    have hP := (hX.mul hAn).mul_const (env "m" + 1)⁻¹
    refine HasDerivAt.congr_deriv (by
      first
        | exact hP.add ((hΦ.const_mul _).neg)
        | exact hP.add (hΦ.const_mul _)) ?_
    rw [show (env "c" * t) ^ 2 - 1 = (-1 + env "c" * t) * (1 + env "c" * t) by ring, Real.sqrt_mul (by linarith)]
    simp only [Function.comp_def, id, one_mul, add_sub_cancel_right]
    rw [hkn]
    rw [hkm]
    have hm1 : (km : ℝ) + 1 ≠ 0 := by norm_cast; omega
    push_cast
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.2.2 #3: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (chc : ArccoshDerivativeLaws I) (op : PositiveAddOneNonzeroLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.conditions
      rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.body rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.result
      rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.integrals := by
  intro env hcs t hF
  simp [rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hi1, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbn := chc.eventually_sqrt_factors_defined_ne_zero ic hbb
  have hbbr3 : ∀ᶠ x in 𝓝 t, I.rootDefined (-1 + c * x) 2 := hbbn.1.mono fun _ h => h.1
  have hbbs3 : ∀ᶠ x in 𝓝 t, ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined (I.root (-1 + c * x) 2) (-1)
    :=
    hbbn.2.mono fun _ h => Or.inl h.1
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c * x) 2 := hbbn.1.mono fun _ h => h.2
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∨ P.powDefined (I.root (1 + c * x) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h.2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbbr32 := ic.root_sq _ hbbr3.self_of_nhds
  have hbbs3u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr3.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds)
  have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arccosh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by exact op.add_one_ne _ ho1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c * x) 2 = 0 ∧ ¬I.root (-1 + c * x) 2 = 0 ∨ P.powDefined
    (I.root (1 + c * x) 2 * I.root (-1 + c * x) 2) (-1) := by
    filter_upwards [hba, hbb, hbc, hbbr3, hbbs3, hbbr5, hbbs5] with x hba hbb hbc hbbr3 hbbs3 hbbr5
      hbbs5
    have hba0 := K.ne_zero _ _ hba
    have hbc0 := K.ne_zero _ _ hbc
    have hbbs30 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs3
    have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd1.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arccosh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (chc.arccosh _ hbb.self_of_nhds hbbs3u0)
    ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arccosh (c * t)) n / (a + b * I.fn UnaryOperation.arccosh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbbr3 hbbs3 hbbr5 hbbs5 hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arccosh (c * t)) n = W2 at *
  generalize I.fn UnaryOperation.arccosh (c * t) = z1 at *
  generalize I.root (-1 + c * t) 2 = z2 at *
  generalize I.root (1 + c * t) 2 = z3 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t m = W4 at *
  generalize hz3 : a + b * z1 = z3 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz3
  grind

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_real : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .real :=
  rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real ArccoshDerivativeLaws.real PositiveAddOneNonzeroLaws.real
    StrictOrderLaws.real

theorem rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_complex : rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_02_02Rule003XPowerTimesPowerOfLinearInArccoshReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    ArccoshDerivativeLaws.complex PositiveAddOneNonzeroLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_07.StatedRules001To012OfArctanhOrArccothOfBinomialPowerOrLinearInExp
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_two
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_real_integer_exponents : rubi07_03_07Rule002ArccothOfBinomialReduction.Holds .real := by
  change ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule002ArccothOfBinomialReduction.conditions rubi07_03_07Rule002ArccothOfBinomialReduction.body rubi07_03_07Rule002ArccothOfBinomialReduction.result rubi07_03_07Rule002ArccothOfBinomialReduction.integrals
  intro env _ t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have h2 : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (t : ℝ) (h : Defined FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule002ArccothOfBinomialReduction.body) :
      (n<0 → t≠0) ∧ 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) ≠ 0 ∧ HasDerivAt
      (fun z => Real.artanh (env "a"+env "b"*z^n)⁻¹)
        ((env "b"*((n:ℝ)*t^(n-1))) / (1 - (env "a" + env "b" * t^n)^2)) t := by
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn] at h
    have dn : n<0 → t≠0 := by tauto
    have u : HasDerivAt (fun z => env "a"+env "b"*z^n) (env "b"*((n:ℝ)*t^(n-1))) t :=
      (((hasDerivAt_zpow n t (by by_cases ne:t=0; exact Or.inr (by by_contra! h; exact dn h ne); exact Or.inl ne)).const_mul (env "b")).const_add (env "a"))
    have nz : env "a"+env "b"*t^n ≠ 0 := by tauto
    obtain ⟨nzD,dd⟩ := Toolkit.hasDerivAt_artanh_inv_and_ne_zero u nz (by tauto) (by tauto)
    refine ⟨dn,?_,dd⟩
    convert nzD using 1; ring
  obtain ⟨dom,nz,ang⟩ := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi07_03_07Rule002ArccothOfBinomialReduction,List.mem_cons,List.not_mem_nil,or_false] at hj
    subst j
    filter_upwards [source] with z h
    obtain ⟨dn,ne,_⟩ := point z h
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,FieldInterpretation.real,hn,h2,Toolkit.real_zpow_two_mul] at h ⊢
    grind
  · filter_upwards [source] with z h
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,h2] at h ⊢
    tauto
  · have s := slopes (rubi07_03_07Rule002ArccothOfBinomialReduction.integrals[0]!) (by simp [rubi07_03_07Rule002ArccothOfBinomialReduction])
    norm_num [rubi07_03_07Rule002ArccothOfBinomialReduction,Defined,eval,assignmentWithIntegralValues,FieldInterpretation.real,hn,h2,Toolkit.real_zpow_two_mul] at s ⊢
    apply (((hasDerivAt_id t).mul ang).add (s.const_mul (env "b"*env "n")).neg).congr_deriv
    simp only [id_eq,one_mul]
    rw [en]
    have eq : 1 +- (env "a")^2 + -(2*env "a"*env "b"*t^n) + -((env "b")^2*(t^n)^2) = 1 - (env "a" + env "b" * t^n)^2 := by ring
    rw [eq,div_eq_mul_inv]
    linear_combination (env "b") * (1-(env "a"+env "b"*t^n)^2)⁻¹ * (Toolkit.mul_int_mul_zpow_sub_one t n dom)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

theorem rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04_holds_real_integer_exponents : rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.conditions rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.result rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body → (k < 0 → w ≠ 0) ∧ -1 < (env "a" + env "b" * w ^ k) ∧ (env "a" + env "b" * w ^ k) < 1 := by
    intro w h
    simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, FieldInterpretation.real, hk] at h
    first | exact h | tauto
  have hDnz : ∀ w, -1 < (env "a" + env "b" * w ^ k) → (env "a" + env "b" * w ^ k) < 1 → (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    first | done | tauto
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.result) =
        fun w => w * Real.artanh (env "a" + env "b" * w ^ k) + -1 * env "b" * env "n" * Φ "I1" w := by
      funext w; simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04.body = Real.artanh (env "a" + env "b" * t ^ k) := by
      simp [rubi07_03_07Rule001ArctanhOfBinomialReductionCopyFrom07_03_04, eval, FieldInterpretation.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "a" + env "b" * w ^ k)) (env "b" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "b")).const_add (env "a"))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "b" * Q) * tk

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_real_integer_exponents : rubi07_03_07Rule001ArctanhOfBinomialReduction.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_03_07Rule001ArctanhOfBinomialReduction.conditions rubi07_03_07Rule001ArctanhOfBinomialReduction.body rubi07_03_07Rule001ArctanhOfBinomialReduction.result rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals
  intro env hc t hF
  rcases hk : intValue? (env "n") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk] at h
  have h_n : env "n" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hk
  have e2 : intValue? (2 * env "n") = some (2 * k) := (intValue?_eq_some_iff _ _).2 (by rw [h_n]; push_cast; ring)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hsq : ∀ w : ℝ, w ^ (2 * k) = (w ^ k) ^ 2 := fun w => by rw [mul_comm, zpow_mul]; norm_cast
  have hBody : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_07Rule001ArctanhOfBinomialReduction.body → (k < 0 → w ≠ 0) ∧ -1 < (env "a" + env "b" * w ^ k) ∧ (env "a" + env "b" * w ^ k) < 1 := by
    intro w h
    simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, FieldInterpretation.real, hk] at h
    first | exact h | tauto
  have hDnz : ∀ w, -1 < (env "a" + env "b" * w ^ k) → (env "a" + env "b" * w ^ k) < 1 → (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := by
    intro w h1 h2; nlinarith
  obtain ⟨hw0, hd1, hd2⟩ := hBody t hF.self_of_nhds
  have hor : t ≠ 0 ∨ 0 ≤ k := by
    by_cases h : k < 0
    · exact Or.inl (hw0 h)
    · exact Or.inr (by omega)
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [Defined, eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
    have hA1 := hb.1
    have hA2 : 2 * k < 0 → ¬ w = 0 := fun h => hb.1 (by omega)
    have hDw : (1 - (env "a" + env "b" * w ^ k) ^ 2) ≠ 0 := hDnz w hb.2.1 hb.2.2
    refine ⟨hA1, ?_⟩
    try refine ⟨⟨hA1, hA2⟩, ?_⟩
    try refine ⟨hA2, ?_⟩
    intro h0; apply hDw; linear_combination h0
  · filter_upwards [hF] with w hw
    have hb := hBody w hw
    simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    first | done | tauto
  · simp only [rubi07_03_07Rule001ArctanhOfBinomialReduction, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") (t ^ k * (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hk, e2, i2, im1, hsq]
      first | ring1 | (left; ring1) | trivial | simp
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals.map (·.1)) Φ "x" w) rubi07_03_07Rule001ArctanhOfBinomialReduction.result) =
        fun w => w * Real.artanh (env "a" + env "b" * w ^ k) + -1 * env "b" * env "n" * Φ "I1" w := by
      funext w; simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, eval, assignmentWithIntegralValues, FieldInterpretation.real, hk]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_07Rule001ArctanhOfBinomialReduction.body = Real.artanh (env "a" + env "b" * t ^ k) := by
      simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, eval, FieldInterpretation.real, hk]
    rw [hfun, hEF]
    have hu : HasDerivAt (fun w => (env "a" + env "b" * w ^ k)) (env "b" * ((k : ℝ) * t ^ (k - 1))) t := by
      simpa using (((hasDerivAt_zpow k t hor).const_mul (env "b")).const_add (env "a"))
    have hA := (Toolkit.hasDerivAt_artanh_of_mem hd1 hd2).comp t hu
    refine (((hasDerivAt_id t).mul hA).add (hΦ'.const_mul _)).congr_deriv ?_
    have tk := Toolkit.int_mul_zpow_pred t k
    rw [h_n]
    simp only [id, one_mul, Function.comp_def]
    generalize (1 - (env "a" + env "b" * t ^ k) ^ 2)⁻¹ = Q
    linear_combination (env "b" * Q) * tk

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.7 #1: rewriting as another integral. -/
theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule001ArctanhOfBinomialReduction.conditions
      rubi07_03_07Rule001ArctanhOfBinomialReduction.body rubi07_03_07Rule001ArctanhOfBinomialReduction.result
      rubi07_03_07Rule001ArctanhOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule001ArctanhOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n) ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbbi] with x hba hbb hbbi
    have hba0 := K.ne_zero _ _ hba
    have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => a + b * P.pow v n)
    (ic.hasDerivAt_arctanh _ hbb.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _))).fun_add ((h1.const_mul _).fun_neg)).congr_deriv
    ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbbi hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh (a + b * P.pow t n) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  generalize hz3 : 1 + (-(a + b * W2) ^ 2) = z3 at *
  field_simp
  subst hz3
  grind

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_real : rubi07_03_07Rule001ArctanhOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_complex : rubi07_03_07Rule001ArctanhOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule001ArctanhOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

/-- 7.3.7 #2: rewriting as another integral. -/
theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_07Rule002ArccothOfBinomialReduction.conditions
      rubi07_03_07Rule002ArccothOfBinomialReduction.body rubi07_03_07Rule002ArccothOfBinomialReduction.result
      rubi07_03_07Rule002ArccothOfBinomialReduction.integrals := by
  intro env _ t hF
  simp [rubi07_03_07Rule002ArccothOfBinomialReduction, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(a + b * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(a + b * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hba.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -a ^ 2 + -(2 * a * b * P.pow x (n)) + -(b ^ 2 * P.pow x (2 * n)) =
    0 ∨ P.powDefined (1 + (-a ^ 2) + (-(2 * a * b * P.pow x n)) + (-(b ^ 2 * P.pow x (2 * n))))
    (-1) := by
    filter_upwards [hba, hbb, hbc, hbci] with x hba hbb hbc hbci
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbb
    have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci
    have hbaw := al.ne_zero _ _ hba
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba hba (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((hasDerivAt_id' t).fun_mul (hasDerivAt_fun_comp (f := fun v => (a + b * P.pow v n)⁻¹)
    (ic.hasDerivAt_arctanh _ hbc.self_of_nhds) ((((K.hasDerivAt_comp_div (f := fun v => v) hba.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).const_add _).fun_inv hbb0))).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hba.self_of_nhds hba.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbci hd1 h1 hp1
  generalize I.fn UnaryOperation.arctanh ((a + b * P.pow t n)⁻¹) = z1 at *
  generalize P.pow t (2 * n) = W1 at *
  generalize P.pow t n = W2 at *
  have hfa1 : 1 + (-(a + b * W2)⁻¹ ^ 2) = (1 + (-(a + b * W2) ^ 2)) * (-((a + b * W2) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(a + b * W2) ^ 2) ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + (-(a + b * W2) ^ 2) = zW at *
  generalize hz2 : a + b * W2 = z2 at *
  field_simp
  subst hz2
  grind

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_real : rubi07_03_07Rule002ArccothOfBinomialReduction.HoldsForAllExponents .real :=
  rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_07Rule002ArccothOfBinomialReduction_holds_complex : rubi07_03_07Rule002ArccothOfBinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_07Rule002ArccothOfBinomialReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

end

end OSR.Rubi

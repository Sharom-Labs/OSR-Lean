module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter07.Section07_03_02.Lemmas.ScaledPowers
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicTangent
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem Section07_03_02.hasDerivAt_artanh_inv_comp {q t : ℝ} {u : ℝ → ℝ} {v : ℝ} (h : HasDerivAt u v t)
    (hq : u t = q) (nz : q≠0) (lo : -1<q⁻¹) (hi : q⁻¹<1) :
    HasDerivAt (fun x => Real.artanh (u x)⁻¹) ((1-q^2)⁻¹*v) t := by
  subst q
  apply ((RealDerivatives.hasStrictDerivAt_artanh lo hi).hasDerivAt.comp t (h.inv nz)).congr_deriv
  have h1 := one_sub_sq_ne_zero_of_abs_ne_one (Or.inr ⟨lo,hi⟩)
  have h2 := one_sub_sq_ne_zero_of_abs_ne_one (q:=(u t)⁻¹) (Or.inl ⟨lo,hi⟩)
  have flip : -1+(u t)^2 ≠ 0 := by intro hh; apply h1; linarith
  field_simp [nz, h1, h2]
  ring_nf
  field_simp [flip]
  ring

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1)))))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n")) (.pow (.app2 .mul (.pow (.var "d") (.var "n")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.var "n"))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "m", "n"]
  conditions := [.int (.var "n"),
    .ne (.var "m") (.int (-1)),
    .ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 14212
  description := "RUBI 7.3.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.2 (d x)^m (a+b arctanh(c x^n))^p.m#16"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body (leftSummandOrSelf rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result) (rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.integrals[0]!).2
    (leftFactorOfRightSummandOrOne rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at h
  have gn := hc _ (show rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions[0]! ∈ rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate])
  obtain ⟨_,n,hn⟩ := gn
  change intValue? (env "n") = some n at hn
  have em := (intValue?_eq_some_iff _ _).mp hm
  have en := (intValue?_eq_some_iff _ _).mp hn
  have hp : intValue? (env "m"+1) = some (m+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hs : intValue? (env "m"+env "n") = some (m+n) := (intValue?_eq_some_iff _ _).2 (by rw [em,en]; push_cast; ring)
  have h2n : intValue? (2*env "n") = some (2*n) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have gd := hc _ (show rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions[2]! ∈ rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate])
  ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im, Condition.Holds] at gd
  have hdn := zpow_ne_zero n gd.1
  have hdom := hF.self_of_nhds
  ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hdom
  have hmt : m<0 → t≠0 := by tauto
  have hnt : n<0 → t≠0 := by tauto
  have np (w : ℝ) (H : Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body) :
      1+ -(env "c"^2*w^(2*n)) ≠ 0 := by
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at H
    rw [Toolkit.real_zpow_two_mul]
    have hh := one_sub_sq_ne_zero_of_abs_ne_one (q:=env "c"*w^n) (Or.inr (by simpa [mul_inv_rev] using (show _ from H.2.2)))
    convert hh using 1; ring
  refine ⟨?_, ?_, ?_⟩
  · ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    grind only
  · filter_upwards [hF] with w hw
    have nn := np w hw
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im] at hw ⊢
    grind only
  · have hpow := (hasDerivAt_zpow (m+1) (env "d"*t)
      (by by_cases h : m<0; exact Or.inl (mul_ne_zero gd.1 (hmt h)); exact Or.inr (by omega))).comp t ((hasDerivAt_id t).const_mul (env "d"))
    have hx := (hasDerivAt_zpow n t (by by_cases h : n<0; exact Or.inl (hnt h); exact Or.inr (by omega))).const_mul (env "c")
    have hnz : env "c"*t^n ≠ 0 := by simp only [ne_eq, mul_eq_zero, not_or]; tauto
    have hh : -1<(env "c"*t^n)⁻¹ ∧ (env "c"*t^n)⁻¹<1 := by simp only [mul_inv_rev]; tauto
    have hAt := Section07_03_02.hasDerivAt_artanh_inv_comp hx rfl hnz hh.1 hh.2
    have hAng := (hAt.const_mul (env "b")).const_add (env "a")
    ruleNorm [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, hm, hn, hp, hs, h2n, i2, im]
    have dG := (hpow.mul hAng).mul_const ((env "m"+1)⁻¹*(env "d")⁻¹)
    simp only [Function.comp_def, mul_inv_rev, Pi.mul_apply] at dG
    apply dG.congr_deriv
    have hw := Section07_03_02.intCast_mul_scaled_zpow_mul_zpow_sub_one (env "d") t m n gd.1 hmt hnt
    rw [← en] at hw
    have hq := np t hF.self_of_nhds
    simp only [Int.cast_add, Int.cast_one, ← em, ← en,
      sub_eq_add_neg, mul_pow, ← Toolkit.real_zpow_two_mul]
    field_simp [gd.1,gd.2,hq,hdn] at hw ⊢
    clear * - hw
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.2 #16: rewriting as another integral. -/
theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.conditions
      rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.body rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.result
      rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hn1, hn2, hn3⟩ := hcs
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (2 * n) :=
    hbb.mono fun x h => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) h h (by push_cast; ring)).1
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + n) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 d :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base d t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hg1 : ¬P.pow (d) (n) = 0 := by exact al.ne_zero _ _ (by tauto)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬1 + -(c ^ 2 * P.pow x (2 * n)) = 0 ∨ P.powDefined
    (1 + (-(c ^ 2 * P.pow x (2 * n)))) (-1) := by
    filter_upwards [hba, hbb, hbc, hbd, hbdi, hbi] with x hba hbb hbc hbd hbdi hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi
    have hbi0 := K.ne_zero _ _ hbi
    have := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb hbb (by push_cast; ring)).2
    simp only [zpow_ofNat] at this
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (((hasDerivAt_fun_comp (f := fun v => (c * P.pow v n)⁻¹)
    (ic.hasDerivAt_arctanh _ hbd.self_of_nhds) (((K.hasDerivAt_comp_div (f := fun v => v) hbb.self_of_nhds
    (hasDerivAt_id' t)).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp2 : P.pow (d * t) (m + n) = P.pow (d * t) m * P.pow (d * t) n := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (1) (0) (m + n) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_one, pow_zero]
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp3 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1, hp2, hp3]
  simp only [hmp]
  clear hba hbb hbc hbd hbdi hbi hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d * t) (m + 1) = W1 at *
  generalize P.pow (d * t) (m + n) = W2 at *
  generalize P.pow (d * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  generalize P.pow d n = W6 at *
  have hfa1 : 1 + (-(c * W5)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W5 ^ 2))) * (-((c * W5) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W5 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W5 ^ 2)) = zW at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_off_all_cuts : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    PowerAlgebraLaws.complex

theorem rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_complex : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- rubi732r19Old: rewriting as the same integral. -/
theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.conditions
      rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.body rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.result
      rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_real : rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_complex : rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule023XPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- rubi732r20Old: rewriting as the same integral. -/
theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.conditions
      rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.body rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.result
      rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_real : rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_complex : rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule024XPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_complex : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy_holds_real_integer_exponents : rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "d") (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy, rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "m") (.int (-1))) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h1 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_02Rule020XPowerTimesLinearInArccothOfXPowerReductionListCopyNondegenerate_holds_real_integer_exponents

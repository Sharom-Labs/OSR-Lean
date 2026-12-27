module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.Toolkit.RealLinePowerLaws
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas
import OSR.Rubi.Chapter01.Section01_01_01_01.Lemmas.PowerLaws

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

/-- Release 1.1.1.1 #26: at `n = 2`, `p = 1/4`, all other constants `1` and `x = -1` the integrand
is defined, but the integral contains `x^(1/2)`. -/
theorem rubi01_01_01_01Rule026XPowerRewriting_not_holds_real : ¬rubi01_01_01_01Rule026XPowerRewriting.HoldsForAllExponents .real := by
  intro h
  let env : String → ℝ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule026XPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real env c := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℝ), DefinedWithPowers FieldInterpretation.real PowerExtension.real (Function.update env "x" v)
      rubi01_01_01_01Rule026XPowerRewriting.body := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℝ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      hne.mono fun x hx => Or.inl (sq_pos_of_ne_zero hx)⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule026XPowerRewriting, env] at hI
  exact hI.elim (by norm_num) (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

/-- The same constants over `ℂ`, where the powers are principal. -/
theorem rubi01_01_01_01Rule026XPowerRewriting_not_holds_complex : ¬rubi01_01_01_01Rule026XPowerRewriting.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  intro h
  let env : String → ℂ := fun s => if s = "p" then 1/4 else if s = "n" then 2 else 1
  have hcs : ∀ c ∈ rubi01_01_01_01Rule026XPowerRewriting.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex
      env c := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    exact fun k hk => Section01.not_int_of_int_mul_eq_of_not_dvd 1 4 (by norm_num) (by norm_num) ⟨k, (intValue?_eq_some_iff _ _).1 hk⟩
  have hF : ∀ᶠ v in 𝓝 (-1 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update env "x" v)
      rubi01_01_01_01Rule026XPowerRewriting.body := by
    simp [rubi01_01_01_01Rule026XPowerRewriting, env]
    have hne : ∀ᶠ x in 𝓝 (-1 : ℂ), x ≠ 0 := eventually_ne_nhds (by norm_num)
    exact ⟨hne.mono fun x hx => Or.inr ⟨hx, 2, by norm_num⟩,
      Section01_01_01_01.eventually_sq_mem_slitPlane_near_neg_one.mono fun x hx => Or.inl hx⟩
  have hI := ((h env hcs (-1) hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi01_01_01_01Rule026XPowerRewriting, env] at hI
  exact hI.elim Section01.neg_one_not_mem_slitPlane (Section01.not_int_of_int_mul_eq_of_not_dvd (1) 2 (by norm_num) (by norm_num))

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
variable {K : Type} [NontriviallyNormedField K]

/-- At p=1/2, a=0, b=c=d=e=n=1 and x=-2, both printed
square-root arguments are negative, while the source ratio stays positive
on an open neighbourhood. This uses the ordinary partial real square root. -/
theorem rubi01_04_01Rule057FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting_sqrt_quotient_real_counterexample_numbers :
    (∀ x ∈ Set.Ioo (-3:ℝ) (-1), 0 < x/(1+x)) ∧
    ((-2:ℝ)/(1+(-2))=2) ∧ ¬∃ u v : ℝ, u^2 = -2 ∧ v^2 = -1 := by
  refine ⟨?_, by norm_num, ?_⟩
  · intro x hx
    exact div_pos_of_neg_of_neg (by linarith [hx.2]) (by linarith [hx.2])
  · rintro ⟨u,v,hu,_⟩
    nlinarith [sq_nonneg u]

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.Rubi OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section01_01_01_01.string_a_ne_x : ("a" : String) ≠ "x" := by decide

/-- `∫ a = a x` in any interpretation. -/
theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) : AntiderivativeHolds I "x" rubi01_01_01_01Rule030ConstantClosedForm.body rubi01_01_01_01Rule030ConstantClosedForm.result := by
  intro env t _
  simp only [rubi01_01_01_01Rule030ConstantClosedForm, Defined, eval, Function.update_self, Function.update_apply, Section01_01_01_01.string_a_ne_x, ite_false,
    and_self, Filter.eventually_true, true_and]
  exact ((hasDerivAt_id' t).const_mul (env "a")).congr_deriv (mul_one _)

theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule030ConstantClosedForm.Holds .real :=
  antiderivativeHoldsUnderConditions_nil.2 (rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real)

theorem rubi01_01_01_01Rule030ConstantClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule030ConstantClosedForm.Holds .complex :=
  antiderivativeHoldsUnderConditions_nil.2 (rubi01_01_01_01Rule030ConstantClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- A power of `a / x` with a non-integer exponent. -/
theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule025XPowerClosedForm.conditions rubi01_01_01_01Rule025XPowerClosedForm.body rubi01_01_01_01Rule025XPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule025XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "p" = p at *
  have hp : p + -1 ≠ 0 := by
    intro h
    exact hcs 1 (by rw [eq_neg_of_add_eq_zero_left h]; simp)
  obtain ⟨hx, hA⟩ := hF
  simp only [K.pow_neg_one] at *
  have ht : t ≠ 0 := by
    have := K.ne_zero _ _ hA.self_of_nhds
    exact fun h => this (by simp [h])
  refine ⟨⟨⟨hx, hA.mono fun v hv => K.defined_add_neg_one hv⟩, Or.inl hp⟩, ?_⟩
  have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  convert ((K.hasDerivAt_comp_div (f := fun v => a * v⁻¹) (K.defined_add_neg_one hA0)
    ((hasDerivAt_inv ht).const_mul a)).const_mul (-a)).mul_const ((p + -1)⁻¹) using 1
  · funext v; ring
  rw [K.pow_add_neg_one p hu]
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  field_simp

theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_real : rubi01_01_01_01Rule025XPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule025XPowerClosedForm_holds_complex : rubi01_01_01_01Rule025XPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule025XPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Substitution `u = x ^ n` when `(m + 1) / n` is an integer. -/
theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_01_01Rule027TwoXPowersSubstitution.conditions rubi01_01_01_01Rule027TwoXPowersSubstitution.body rubi01_01_01_01Rule027TwoXPowersSubstitution.result
      rubi01_01_01_01Rule027TwoXPowersSubstitution.integrals rubi01_01_01_01Rule027TwoXPowersSubstitution.substs := by
  intro env hcs t hF
  have hc := hcs _ (List.mem_singleton.2 rfl)
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedWithPowers, evalWithPowers] at hd hk
  simp [rubi01_01_01_01Rule027TwoXPowersSubstitution, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hM0 := hM.self_of_nhds; have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have ht := K.ne_zero _ _ hM0
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hx : P.pow t n ≠ 0 := right_ne_zero_of_mul hu
  have hka : P.powDefined a ((m + 1) * n⁻¹ + -1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring]
    exact K.int_defined a _ ha
  have hkv : P.pow a ((m + 1) * n⁻¹ + -1) = a ^ (k - 1) := by
    rw [hk, show (k : 𝕜) + -1 = ((k - 1 : ℤ) : 𝕜) by push_cast; ring, K.pow_int]
  have hshift : (m + 1) * n⁻¹ + p + -1 = p + ((k - 1 : ℤ) : 𝕜) := by
    rw [hk]; push_cast; ring
  have hcont : Tendsto (fun u : 𝕜 => a * u) (𝓝 (P.pow t n)) (𝓝 (a * P.pow t n)) :=
    (continuous_const.mul continuous_id).tendsto _
  refine ⟨⟨hN, Or.inl hn, ?_⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, hka⟩, Or.inl ⟨hn, hkv ▸ zpow_ne_zero _ ha⟩⟩, ?_⟩⟩
  · rw [hshift]
    exact hcont.eventually (K.defined_nhds _ _ (K.shift_defined _ _ _ hA0))
  convert (hΦ.comp t (K.hasDerivAt_pow_div hN0)).const_mul
    ((n * P.pow a ((m + 1) * n⁻¹ + -1))⁻¹) using 1
  · rfl
  have hm : P.pow t m * t = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← K.pow_add_one m ht, ← hk]
    congr 1; field_simp
  rw [hkv, hshift, K.pow_add_int _ _ _ hu, mul_zpow, zpow_sub_one₀ hx, ← hm]
  have hak := zpow_ne_zero (k - 1) ha
  field_simp

theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_real : rubi01_01_01_01Rule027TwoXPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_complex : rubi01_01_01_01Rule027TwoXPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule027TwoXPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

/-- A power of `x` is absorbed by the power of `a x ^ n` when `m / n` is an integer. -/
theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (L : Toolkit.PowerLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_01Rule028TwoXPowersRewriting.conditions rubi01_01_01_01Rule028TwoXPowersRewriting.body rubi01_01_01_01Rule028TwoXPowersRewriting.result
      rubi01_01_01_01Rule028TwoXPowersRewriting.integrals := by
  intro env hcs t hF
  have hc := hcs (.int (.app2 .mul (.var "m") (.pow (.var "n") (.int (-1)))))
    (by simp [rubi01_01_01_01Rule028TwoXPowersRewriting])
  obtain ⟨hd, k, hk⟩ := hc
  replace hk := (I.toInt?_eq _ _).1 hk
  simp [DefinedWithPowers, evalWithPowers] at hd hk
  simp [rubi01_01_01_01Rule028TwoXPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  have hn : n ≠ 0 := hd.elim id (K.ne_zero _ _)
  obtain ⟨hM, hN, hA⟩ := hF
  have hN0 := hN.self_of_nhds; have hA0 := hA.self_of_nhds
  have hu := K.ne_zero _ _ hA0
  have ha : a ≠ 0 := left_ne_zero_of_mul hu
  have hak := zpow_ne_zero k ha
  rw [hk]
  refine ⟨⟨hN, Or.inl hn, hA.mono fun v hv => K.shift_defined _ _ k hv⟩, fun Φ hΦ =>
    ⟨⟨⟨Or.inl hn, K.int_defined a k ha⟩, Or.inl (by rw [K.pow_int]; exact hak)⟩, ?_⟩⟩
  convert hΦ.const_mul ((P.pow a k)⁻¹) using 1
  have hm : P.pow t m = P.pow t n ^ k := by
    rw [← L.pow_mul_int t n k hN0, ← hk]
    congr 1; field_simp
  rw [K.pow_int, K.pow_add_int _ _ _ hu, mul_zpow, hm]
  field_simp

theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_real : rubi01_01_01_01Rule028TwoXPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section01_01_01_01.PowerLaws.real

theorem rubi01_01_01_01Rule028TwoXPowersRewriting_holds_complex : rubi01_01_01_01Rule028TwoXPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule028TwoXPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section01_01_01_01.PowerLaws.complex

end

end OSR.Rubi

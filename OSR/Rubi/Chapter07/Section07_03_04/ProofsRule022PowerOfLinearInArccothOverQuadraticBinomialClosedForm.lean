module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter07.Section07_03_04.StatedRules013To029WithPowersOfQuadraticBinomial
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.Functions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.HyperbolicDerivatives
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01 with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15405
  description := "RUBI 7.3.1 #36"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p:36" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.1 u (a+b arctanh(c x^n))^p.m#36"

/-- integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.var "p")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int (-1))))
  result := (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.app2 .add (.var "p") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int (-1))))
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .ne (.var "p") (.int (-1)),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0)]
  priority := 15206
  description := "RUBI 7.3.4 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p:16" "7 Inverse hyperbolic functions/7.3 Inverse hyperbolic tangent/7.3.4 u (a+b arctanh(c x))^p.m#16"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result
  intro env hc t hF
  have hW : env "b" * env "c" * env "d" * (env "p" + 1) ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d"))
      (.app2 .add (.var "p") (.int 1))) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "c" ^ 2 * env "d" + env "e" = 0 := by
    have h := hc (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e"))
      (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] using h
  rcases hkp : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp] at h
  have hp : env "p" = (k : ℝ) := (intValue?_eq_some_iff _ _).1 hkp
  have e1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [hp]; push_cast; ring)
  have hW' := hW
  simp only [mul_ne_zero_iff] at hW'
  obtain ⟨⟨⟨hb, hcz⟩, hd⟩, hp1⟩ := hW'
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body →
      w ≠ 0 ∧ (-1 < w⁻¹ * (env "c")⁻¹ ∧ w⁻¹ * (env "c")⁻¹ < 1) ∧
        (k < 0 → env "a" + env "b" * Real.artanh (w⁻¹ * (env "c")⁻¹) ≠ 0) := by
    intro w h
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two] at h
    tauto
  refine ⟨?_, ?_⟩
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, Defined, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one, hb, hcz, hd, hp1, h.1,
      h.2.1.1, h.2.1.2]
    intro hk
    exact h.2.2 (by omega)
  · have ht := hD t hF.self_of_nhds
    have hct : env "c" * t ≠ 0 := mul_ne_zero hcz ht.1
    have hinv : (env "c" * t)⁻¹ = t⁻¹ * (env "c")⁻¹ := mul_inv_rev _ _
    have h1 : -1 < (env "c" * t)⁻¹ := by rw [hinv]; exact ht.2.1.1
    have h2 : (env "c" * t)⁻¹ < 1 := by rw [hinv]; exact ht.2.1.2
    set U := env "a" + env "b" * Real.artanh (env "c" * t)⁻¹ with hU
    have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result) =
        fun w => (env "a" + env "b" * Real.artanh (env "c" * w)⁻¹) ^ (k + 1) *
          (env "b" * env "c" * env "d" * (env "p" + 1))⁻¹ := by
      funext w; simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, e1, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body =
        U ^ k * (env "d" + env "e" * t ^ 2)⁻¹ := by
      simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, eval, FieldInterpretation.real, hkp, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, hU]
    rw [hfun, hE]
    have hz : U ≠ 0 ∨ 0 ≤ k + 1 := by
      by_cases h : k < 0
      · exact Or.inl (by rw [hU, hinv]; exact ht.2.2 h)
      · exact Or.inr (by omega)
    have hM := (((Toolkit.hasDerivAt_artanh_of_mem h1 h2).comp t
      (((hasDerivAt_id' t).const_mul (env "c")).inv hct)).const_mul (env "b")).const_add (env "a")
    refine (((hasDerivAt_zpow (k + 1) U hz).comp t hM).mul_const _).congr_deriv ?_
    simp only [add_sub_cancel_right]
    have hk1 : ((k + 1 : ℤ) : ℝ) = env "p" + 1 := by rw [hp]; push_cast; ring
    have hy2 : ((env "c" * t)⁻¹) ^ 2 < 1 := by nlinarith [h1, h2]
    have hm : (env "c" * t) ^ 2 * ((env "c" * t)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hct, one_pow]
    have hgt : 1 < (env "c" * t) ^ 2 := by nlinarith [hm, hy2, sq_nonneg ((env "c" * t)⁻¹)]
    have hne : 1 - (env "c" * t) ^ 2 ≠ 0 := by linarith
    have hne' : 1 - ((env "c" * t)⁻¹) ^ 2 ≠ 0 := by linarith
    have hden : env "d" + env "e" * t ^ 2 = env "d" * (1 - (env "c" * t) ^ 2) := by
      linear_combination t ^ 2 * hrel
    rw [hk1, hden]
    generalize U ^ k = P
    have ht0 : t ≠ 0 := ht.1
    field_simp
    rw [show env "c" ^ 2 * t ^ 2 - 1 = -(1 - env "c" ^ 2 * t ^ 2) by ring, div_neg, neg_neg]

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.conditions rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.body
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormNondegenerate.result
  exact rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.3.1 #36: closed form. -/
theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.conditions
      rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.body rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.result := by
  intro env hcs t hF
  simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨⟨hba, hbb⟩, hbc⟩, hbd⟩ := hF
  obtain ⟨he1, hn1, ⟨⟨hn2, hn3⟩, hn4⟩, hn5⟩ := hcs
  have hv1 : e = -(c ^ 2 * d) := by linear_combination he1
  subst hv1
  clear he1
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * x)⁻¹ ^ 2) = 0 ∨ P.powDefined (1 + (-(c * x)⁻¹ ^ 2)) (-1) :=
    hbb.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  obtain ⟨hbaa0, hbab0⟩ :=
    hba.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arctanh ((c * x)⁻¹)) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arctanh ((c * v)⁻¹)) hd1.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => (c * v)⁻¹) (ic.hasDerivAt_arctanh _ hbb.self_of_nhds)
    (((hasDerivAt_id' t).const_mul _).fun_inv (by grind))).const_mul _).const_add _)).mul_const
    _).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = P.pow
    (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p * (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hbc hbd hbbi hd1 hp1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) (p + 1) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * t)⁻¹)) p = W2 at *
  generalize I.fn UnaryOperation.arctanh ((c * t)⁻¹) = z1 at *
  have hfa1 : 1 + (-(c * t)⁻¹ ^ 2) = (1 + (-(c ^ 2 * t ^ 2))) * (-((c * t) ^ 2)⁻¹) := by field_simp
    <;> ring
  have hfa2 : d + (-(c ^ 2 * d)) * t ^ 2 = d * (1 + (-(c ^ 2 * t ^ 2))) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + (-(c ^ 2 * t ^ 2)) ≠ 0 := left_ne_zero_of_mul hbbi0
  generalize hzW : 1 + (-(c ^ 2 * t ^ 2)) = zW at *
  generalize hz5 : a + b * z1 = z5 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .real :=
  rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_off_all_cuts : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsOffAllCuts .complex :=
  rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex

theorem rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_complex : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_real : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm_holds_real_integer_exponents : rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "d")) (.app2 .add (.var "p") (.int 1))) (.int 0))]
    (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm, rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h1 := h (.ne (.var "p") (.int (-1))) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h3 := h (.ne (.var "c") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h4 := h (.ne (.var "p") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      have h5 := h (.ne (.var "d") (.int 0)) (by simp [rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_03_04Rule022PowerOfLinearInArccothOverQuadraticBinomialClosedFormCopyFrom07_03_01Nondegenerate_holds_real_integer_exponents

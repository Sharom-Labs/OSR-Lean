module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To037AndVersion4_16Rules001To005
public import OSR.SymbolicDerivative.Laws
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.SymbolicDerivative.ComplexLaws
import OSR.SymbolicDerivative.OneIntegral
import OSR.SymbolicDerivative.RealLaws
import OSR.Toolkit.BranchCutOpenMap
import OSR.Toolkit.LiteralSubstitution
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℝ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_01Rule015OneOverXClosedForm_not_holds_real_integer_exponents : ¬ rubi01_01_01_01Rule015OneOverXClosedForm.Holds .real := by
  intro valid
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℝ in 𝓝 (-1), Defined FieldInterpretation.real (Function.update (fun _ => 1) "x" z) rubi01_01_01_01Rule015OneOverXClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℝ)≠0 by norm_num)] with z hz
    norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.real,im,hz]
  have bad := (valid (fun _ => 1) (by simp [rubi01_01_01_01Rule015OneOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.real]) (-1) src).1.self_of_nhds
  norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.real] at bad

end

section
open OSR OSR.Calculus Filter Topology

/-- counterexample over ℂ: the witness is in the proof (no finding was recorded for it before core v2). -/
theorem rubi01_01_01_01Rule015OneOverXClosedForm_not_holds_complex_integer_exponents : ¬ rubi01_01_01_01Rule015OneOverXClosedForm.Holds .complex := by
  intro valid
  have im : intValue? (-1:ℂ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have src : ∀ᶠ z : ℂ in 𝓝 (-1), Defined FieldInterpretation.complex (Function.update (fun _ => 1) "x" z) rubi01_01_01_01Rule015OneOverXClosedForm.body := by
    filter_upwards [eventually_ne_nhds (show (-1:ℂ)≠0 by norm_num)] with z hz
    norm_num [rubi01_01_01_01Rule015OneOverXClosedForm,Defined,eval,FieldInterpretation.complex,im,hz]
  have cont := ((valid (fun _ => 1) (by simp [rubi01_01_01_01Rule015OneOverXClosedForm, Condition.Holds, Defined, eval, FieldInterpretation.complex]) (-1) src).2).continuousAt
  have bad := Section01_01_01_01.not_continuousAt_log_of_neg_real_value (hasStrictDerivAt_id (-1:ℂ)) one_ne_zero (by norm_num) (by norm_num)
  apply bad
  simpa [rubi01_01_01_01Rule015OneOverXClosedForm,eval,FieldInterpretation.complex] using cont

end

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate : CalculusRule := {rubi01_01_01_01Rule023LinearPowerClosedForm with
  id := rubi01_01_01_01Rule023LinearPowerClosedForm.id++"Nondegenerate"
  conditions := [.ne (.var "m") (.int (-1))]++[.ne (.var "b") (.int 0)]}

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K]  (I : FieldInterpretation K) :
    AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.body rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.result := by
  intro env guards t source
  have b0 : env "b"≠0 := by
    have H := (guards (.ne (.var "b") (.int 0)) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm])).2.2
    simpa [eval] using H
  have pm : env "m"≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm])).2.2
    simpa [eval] using H
  have m1 : env "m"+1 ≠0 := by intro h;apply pm;linear_combination h
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,hk] at H
  have km := (I.toInt?_eq _ _).1 hk
  have k1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [km];push_cast;ring)
  let U (z:K) := env "a"+env "b"*z
  let D := env "b"*(env "m"+1)
  have dn : D≠0 := mul_ne_zero b0 m1
  have hd (z:K) (h : Defined I (Function.update env "x" z) rubi01_01_01_01Rule023LinearPowerClosedForm.body) : k<0 → U z≠0 := by
    simpa [rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,hk,U] using h
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    have nn (h:k+1<0) := hd z hz (by omega)
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,Defined,eval,im,k1,b0,m1]
    exact nn
  · have ht : U t≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (hd t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have du : HasDerivAt U (env "b") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a")
    have der := (((hasDerivAt_zpow (k+1) (U t) ht).comp t du).const_mul (env "c")).mul_const D⁻¹
    simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate,rubi01_01_01_01Rule023LinearPowerClosedForm,eval,k1,im,hk,-mul_inv_rev]
    apply der.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    dsimp only [D,U]
    rw [←km]
    field_simp

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.Holds .real := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.Holds .complex := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The power interpreter covers integer m. This checks the unchanged source
AST in the supported fragment, including t=0 when its powers are defined. -/
theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x"
    rubi01_01_01_01Rule016XPowerClosedForm.conditions rubi01_01_01_01Rule016XPowerClosedForm.body rubi01_01_01_01Rule016XPowerClosedForm.result := by
  intro env guards t source
  have hm : env "m" ≠ -1 := by
    have H := (guards (.ne (.var "m") (.int (-1))) (by simp [rubi01_01_01_01Rule016XPowerClosedForm])).2.2
    simpa [eval] using H
  rcases hk : I.toInt? (env "m") with _|k
  · have H := source.self_of_nhds
    simp [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk] at H
  have hmk := (I.toInt?_eq _ _).1 hk
  have hk1 : I.toInt? (env "m"+1)=some (k+1) := (I.toInt?_eq _ _).2 (by rw [hmk];push_cast;ring)
  have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have nz : env "m"+1 ≠0 := by intro h;apply hm;linear_combination h
  have da (z:K) (hs : Defined I (Function.update env "x" z) rubi01_01_01_01Rule016XPowerClosedForm.body) : k<0 → z≠0 := by
    simpa [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk] using hs
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hs
    simpa [rubi01_01_01_01Rule016XPowerClosedForm,Defined,eval,hk1,im,nz] using (show k+1<0 → z≠0 from fun h => da z hs (by omega))
  · have ht : t ≠0 ∨ 0≤k+1 := by
      by_cases h : k+1<0
      · exact Or.inl (da t source.self_of_nhds (by omega))
      · exact Or.inr (by omega)
    have D := ((hasDerivAt_zpow (k+1) t ht).const_mul (env "a")).mul_const (env "m"+1)⁻¹
    simp [rubi01_01_01_01Rule016XPowerClosedForm,eval,hk,hk1,im]
    apply D.congr_deriv
    rw [add_sub_cancel_right]
    push_cast
    rw [←hmk]
    field_simp

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule016XPowerClosedForm.Holds .real := rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule016XPowerClosedForm.Holds .complex := rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents (C : DerivativeLaws I) : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsIn I := by
  show AntiderivativeHoldsUnderConditions I "x" rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.conditions rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.body rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.result
  refine antiderivative_holds_of_symbolic_derivative_on_open C _ _ ?_
  intro env hcs t hF
  have hb := hcs (.eq (.var "b") (.int 0)) (by simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase])
  norm_num [Condition.Holds, Defined, eval] at hb
  have h := hF.self_of_nhds
  rcases hm : I.toInt? (env "m") with _ | m
  · simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm] at h
  norm_num [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Defined, eval, hm, hb] at h
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.linearExpression, Toolkit.aPowerM, Defined, IsDifferentiable, derivativeExpr, eval, Expr.varList, hm, hb]
  all_goals grind -ring

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.Holds .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.Holds .complex :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws_integer_exponents DerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The power rule with a constant factor. -/
theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule016XPowerClosedForm.conditions rubi01_01_01_01Rule016XPowerClosedForm.body
      rubi01_01_01_01Rule016XPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule016XPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "m" = m at *
  have hm : m + 1 ≠ 0 := fun h => hcs (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl hm⟩, ?_⟩
  convert ((K.hasDerivAt_pow_sub_one (K.defined_add_one hF.self_of_nhds)).const_mul a).mul_const
    (P.pow (m + 1) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_real : rubi01_01_01_01Rule016XPowerClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule016XPowerClosedForm_holds_complex : rubi01_01_01_01Rule016XPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule016XPowerClosedForm_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The power rule for an affine base of nonzero slope. -/
theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.conditions rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.body
      rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate, rubi01_01_01_01Rule023LinearPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m at *
  obtain ⟨hm', hb⟩ := hcs
  have hm : m + 1 ≠ 0 := fun h => hm' (eq_neg_of_add_eq_zero_left h)
  refine ⟨⟨hF.mono fun v hv => K.defined_add_one hv, Or.inl ⟨hb, hm⟩⟩, ?_⟩
  convert ((K.hasDerivAt_affine_pow_sub_one (K.defined_add_one hF.self_of_nhds)).const_mul c).mul_const
    (P.pow (b * (m + 1)) (-1)) using 1
  rw [K.pow_neg_one, add_sub_cancel_right]
  field_simp

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_off_all_cuts

/-- With zero slope the base is constant, and so is its power. -/
theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.conditions rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.body rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.result := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase, Toolkit.aPowerM, Toolkit.linearExpression, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  obtain ⟨-, hb⟩ := hcs
  simp only [hb, zero_mul, add_zero] at *
  refine ⟨hF.self_of_nhds, ?_⟩
  simpa using (hasDerivAt_id' t).mul_const (env "c" * P.pow (env "a") (env "m"))

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_real : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsForAllExponents .real :=
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws FieldInterpretation.real PowerExtension.real

theorem rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_01Rule023LinearPowerClosedFormConstantCase_holds_of_laws FieldInterpretation.complex PowerExtension.complex

end

/-! Rules that only undo a linear substitution. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_01Rule024LinearPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_01_01_01Rule024LinearPowerSubstitution .real :=
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.real "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

theorem rubi01_01_01_01Rule024LinearPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_01_01_01Rule024LinearPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  substitutionHoldsForAllExponents_linear PowerDerivativeLaws.complex "u0" "u1" rfl rfl (List.mem_of_getElem? (i := 1) rfl)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_complex_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_complex : rubi01_01_01_01Rule023LinearPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_real : rubi01_01_01_01Rule023LinearPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_01_01Rule023LinearPowerClosedForm_holds_real_integer_exponents : rubi01_01_01_01Rule023LinearPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate) rfl []
    (by simp [rubi01_01_01_01Rule023LinearPowerClosedForm, rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate]) (by simp)
    rubi01_01_01_01Rule023LinearPowerClosedFormNondegenerate_holds_real_integer_exponents

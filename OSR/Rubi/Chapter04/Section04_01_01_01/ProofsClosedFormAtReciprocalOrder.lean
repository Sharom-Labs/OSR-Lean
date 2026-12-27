module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules012To021
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-! # An elementary closed form for the reciprocal of a balanced sine binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.MagnitudePowerTransfer Filter Topology

abbrev reciprocalSineAngle : Expr := base "c" "d" (v "x")
abbrev reciprocalSineBase : Expr := add (v "a") (mul (v "b") (.app1 .sin reciprocalSineAngle))

/-- At order −1 no square root or hypergeometric function is needed. -/
def rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder : CalculusRule where
  id := "integration.rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder"
  legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:18"
  shape := .antideriv; x := "x"
  body := rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.body
  result := mul (mul (mul (.int (-1)) (v "b")) (.app1 .cos reciprocalSineAngle)) (inv (mul (v "d") (mul (v "a") reciprocalSineBase)))
  independent := rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.independent
  conditions := [.eq (.var "n") (.int (-1)),
    .eq (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.priority
  description := "RUBI 4.1.1.1 #18: elementary primitive at reciprocal order"
  provenance := rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm.provenance

private theorem hasDerivAt_reciprocal_sine_binomial {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {S C : 𝕜 → 𝕜} {t a b d : 𝕜}
    (hs : HasDerivAt S (C t*d) t) (hc : HasDerivAt C (-S t*d) t)
    (hsc : S t^2 + C t^2 = 1) (ha : a ≠ 0) (hd : d ≠ 0) (hab : a^2 = b^2)
    (hW : a + b*S t ≠ 0) :
    HasDerivAt (fun v => (-b)*C v*(d*(a*(a+b*S v)))⁻¹) (a+b*S t)⁻¹ t := by
  have hD := ((hs.const_mul b).const_add a |>.const_mul a |>.const_mul d)
  refine (((hc.const_mul (-b)).fun_mul (hD.fun_inv (by simpa only using mul_ne_zero hd (mul_ne_zero ha hW)))).congr_deriv ?_)
  field_simp
  ring_nf
  rw [← hab]
  linear_combination a^2 * hsc

private theorem reciprocal_sine_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (sinD : ∀ v, HasDerivAt I.sin (I.cos v) v)
    (cosD : ∀ v, HasDerivAt I.cos (-I.sin v) v)
    (sc : ∀ v, I.sin v^2 + I.cos v^2 = 1) :
    let r := rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder
    AntiderivativeHoldsForAllExponents I P "x" r.conditions r.body r.result := by
  dsimp only
  intro env hc t hF
  simp [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder,
    rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm, reciprocalSineAngle, reciprocalSineBase,
    add, mul, v, base, inv, sqExpr, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two] at hc hF ⊢
  obtain ⟨hn, heq, hd⟩ := hc
  have hab : env "a"^2 = env "b"^2 := by linear_combination heq
  have hnonzero : ∀ᶠ v in 𝓝 t, env "a" + env "b" * I.sin (env "c" + env "d" * v) ≠ 0 :=
    hF.mono fun v hv => K.ne_zero _ _ hv
  have ha : env "a" ≠ 0 := by
    intro hz
    have hb : env "b" = 0 := by
      simpa [hz, pow_two, mul_eq_zero] using hab.symm
    exact hnonzero.self_of_nhds (by simp [hz, hb])
  refine ⟨hnonzero.mono fun v hv => Or.inl ⟨hd, ha, hv⟩, ?_⟩
  rw [hn, K.pow_neg_one]
  have hlin := ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hs := (sinD _).comp t hlin
  have hcos := (cosD _).comp t hlin
  simpa only [neg_one_mul, mul_inv_rev, neg_mul, mul_assoc] using hasDerivAt_reciprocal_sine_binomial (d := env "d")
    (C := fun v => I.cos (env "c" + env "d" * v)) (S := fun v => I.sin (env "c" + env "d" * v))
    (by simpa only [Function.comp_def, mul_one] using hs)
    (by simpa only [Function.comp_def, mul_one] using hcos) (sc _) ha hd hab hnonzero.self_of_nhds

theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder_holds_real :
    rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.HoldsForAllExponents .real :=
  reciprocal_sine_holds (PowerDerivativeLaws.real) Real.hasDerivAt_sin Real.hasDerivAt_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder_holds_complex :
    rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reciprocal_sine_holds (PowerDerivativeLaws.complex) Complex.hasDerivAt_sin Complex.hasDerivAt_cos Complex.sin_sq_add_cos_sq

example :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "c" then 0 else if k = "n" then -1 else 1
    AllConditionsHold .real .real env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.conditions ∧
    TermIsDefined .real .real env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.body := by
  norm_num [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder, rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm,
    add, base, mul, v, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

example :
    let env : String → ℂ := fun k => if k = "x" ∨ k = "c" then 0 else if k = "n" then -1 else 1
    AllConditionsHold .complex .complex env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.conditions ∧
    TermIsDefined .complex .complex env rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder.body := by
  norm_num [rubi04_01_01_01Rule021PowerOfLinearInSinClosedFormAtReciprocalOrder, rubi04_01_01_01Rule021PowerOfLinearInSinClosedForm,
    add, base, mul, v, sqExpr, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi

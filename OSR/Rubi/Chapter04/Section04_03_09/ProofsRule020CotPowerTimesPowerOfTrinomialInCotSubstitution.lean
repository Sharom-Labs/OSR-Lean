module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_03_09.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_03_09.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:14"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "x") (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.pow (.var "f") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "f") (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19688
  description := "RUBI 4.3.9 #14"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:14" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#14"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws_integer_exponents (R : Type) [NontriviallyNormedField R] [CharZero R] [CompleteSpace R] (I : FieldInterpretation R)
    (analytic : ∀ z, (I.fnDefined .cot) z →
      HasStrictDerivAt (I.fn .cot) (-(1+((I.fn .cot) z)^2)) z ∧ 1+((I.fn .cot) z)^2 ≠ 0) :
    SubstitutionHolds I "x" rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.body rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.result rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.integrals rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.body (rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.integrals[0]!).2 (rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:R) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have it : I.toInt? (2:R) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have gg := hc _ (show rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions[0]! ∈ rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Condition.Holds,Defined,eval] at gg
  have ge := hc _ (show rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions[2]! ∈ rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Condition.Holds,Defined,eval] at ge
  have gf := hc _ (show rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions[3]! ∈ rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Condition.Holds,Defined,eval] at gf
  rcases hm : I.toInt? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,hm] at ht
  rcases hn : I.toInt? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,hn] at ht
  rcases hp : I.toInt? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,hp] at ht
  have hn2 : I.toInt? (2*env "n") = some (2*kn) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hn]; push_cast; rfl)
  let ang := fun w : R => env "d"+env "e"*w
  let g := fun w : R => env "f"*(I.fn .cot) (ang w)
  have pole : ∀ᶠ w in 𝓝 t, (I.fnDefined .cot) (ang w) := by
    filter_upwards [hF] with w hw
    rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,hm,hn,hp,gg,hn2] at hw
    exact hw.1.1
  have normDen (w : R) : env "f"^2+(g w)^2=env "f"^2*(1+((I.fn .cot) (ang w))^2) := by dsimp [g]; ring
  have dn (w : R) (pw : (I.fnDefined .cot) (ang w)) : env "f"^2+(g w)^2≠0 := by
    rw [normDen]
    exact mul_ne_zero (pow_ne_zero _ gf) (analytic _ pw).2
  have cancel (w:R) : g w*(env "f")⁻¹=(I.fn .cot) (ang w) := by dsimp [g]; field_simp [gf]
  have dz : HasStrictDerivAt ang (env "e") t := by
    simpa [ang] using (((hasStrictDerivAt_id t).const_mul (env "e")).const_add (env "d"))
  have dg : HasStrictDerivAt g _ t := ((analytic _ pole.self_of_nhds).1.comp t dz).const_mul (env "f")
  have nz : env "f"*(-(1+((I.fn .cot) (ang t))^2)*env "e") ≠ 0 :=
    mul_ne_zero gf (mul_ne_zero (neg_ne_zero.mpr (analytic _ pole.self_of_nhds).2) ge)
  have residual : ∀ᶠ u in 𝓝 (g t), Defined I (Function.update env "x" u) (rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.integrals[0]!).2 := by
    rw [← dg.map_nhds_eq nz, eventually_map]
    filter_upwards [hF,pole] with w hw pw
    rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate, Defined, eval, im, it, hm, hn, hp, gg, hn2, gf, cancel, dn w pw] at hw ⊢
    dsimp only [g,ang]
    simp only [mul_eq_zero, gf, false_or]
    tauto
  have kdef : Defined I env (leftFactorOrSelf rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.result) := by rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,ge]
  refine ⟨kdef, ?_,residual,_,dg.hasDerivAt,?_⟩
  · simpa [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,Defined,eval,ang] using pole
  · rnorm [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate,leftFactorOrSelf,eval,im,it,hm,hn,hp,gg,hn2]
    rw [show env "f"*I.fn .cot (env "d"+env "e"*t)*(env "f")⁻¹ = I.fn .cot (ang t) from cancel t,
        show env "f"^2+(env "f"*I.fn .cot (env "d"+env "e"*t))^2 = env "f"^2*(1+(I.fn .cot (ang t))^2) from normDen t]
    have nzT := (analytic _ pole.self_of_nhds).2
    dsimp only [g,ang] at nzT ⊢
    generalize (I.fn .cot) (env "d"+env "e"*t)=T at nzT ⊢
    field_simp [gf,ge,nzT]
    ring

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.Holds .real := by
  apply rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws_integer_exponents ℝ FieldInterpretation.real
  intro z hz
  change Real.sin z ≠0 at hz
  change HasStrictDerivAt Real.cot (-(1+Real.cot z^2)) z ∧ 1+Real.cot z^2 ≠ 0
  have eq : 1+Real.cot z^2=1/Real.sin z^2 := by
    rw [Real.cot_eq_cos_div_sin]; field_simp [hz]; linear_combination Real.sin_sq_add_cos_sq z
  rw [eq]
  refine ⟨?_, one_div_ne_zero (pow_ne_zero _ hz)⟩
  have der := (Real.hasStrictDerivAt_cos z).div (Real.hasStrictDerivAt_sin z) hz
  have hfun : Real.cos / Real.sin = Real.cot := by funext w; simp [Real.cot_eq_cos_div_sin]
  rw [hfun] at der
  convert der using 1
  field_simp [hz]
  linear_combination Real.sin_sq_add_cos_sq z

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.Holds .complex := by
  apply rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws_integer_exponents ℂ FieldInterpretation.complex
  intro z hz
  change Complex.sin z ≠0 at hz
  change HasStrictDerivAt Complex.cot (-(1+Complex.cot z^2)) z ∧ 1+Complex.cot z^2 ≠ 0
  have eq : 1+Complex.cot z^2=1/Complex.sin z^2 := by
    rw [Complex.cot_eq_cos_div_sin]; field_simp [hz]; linear_combination Complex.sin_sq_add_cos_sq z
  rw [eq]
  refine ⟨?_, one_div_ne_zero (pow_ne_zero _ hz)⟩
  have der := (Complex.hasStrictDerivAt_cos z).div (Complex.hasStrictDerivAt_sin z) hz
  have hfun : Complex.cos / Complex.sin = Complex.cot := by funext w; simp [Complex.cot_eq_cos_div_sin]
  rw [hfun] at der
  convert der using 1
  field_simp [hz]
  linear_combination Complex.sin_sq_add_cos_sq z

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting
  _root_.OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution
  _root_.OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution
  _root_.OSR.Toolkit.conditionBCPlusADNonzero
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem Section04_03_09.real_csc_sq_eq_one_add_cot_sq (z : ℝ) (h : FieldInterpretation.real.fnDefined .cot z) :
    1 + FieldInterpretation.real.fn .cot z ^ 2 ≠ 0 ∧ FieldInterpretation.real.fn .csc z ^ 2 = 1 + FieldInterpretation.real.fn .cot z ^ 2 := by
  have h3 := Toolkit.real_csc_sq_eq_one_add_cot_sq z h
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.real_trig_quotients.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

theorem Section04_03_09.complex_csc_sq_eq_one_add_cot_sq (z : ℂ) (h : FieldInterpretation.complex.fnDefined .cot z) :
    1 + FieldInterpretation.complex.fn .cot z ^ 2 ≠ 0 ∧ FieldInterpretation.complex.fn .csc z ^ 2 = 1 + FieldInterpretation.complex.fn
      .cot z ^ 2 := by
  have h3 := Toolkit.complex_csc_sq_eq_one_add_cot_sq z h
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.complex_trig_quotients.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

omit [CharZero 𝕜] in
/-- 4.3.9 #14: rewriting as another integral. -/
theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd2 : ∀ a b t, I.fnDefined .cot (a + b * t) →
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(1 + I.fn .cot (a + b * t) ^ 2) * b) t)
    (one_cot : ∀ z, I.fnDefined .cot z →
      1 + I.fn .cot z ^ 2 ≠ 0 ∧ I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.conditions
      rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.body
      rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.result rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.integrals
        rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, he, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.fnDefined .cot (d + e * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.fn .cot (d + e * x)) n := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.fn .cot (d + e * x)) (2 * n) := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (f * I.fn .cot (d + e * x)) n +
      c * P.pow (f * I.fn .cot (d + e * x)) (2 * n)) p := by tauto
  have hd := cotd2 d e t hb1.self_of_nhds
  have h0 := (one_cot _ hb1.self_of_nhds).1
  have h2 := hb2.self_of_nhds
  have h3 := hb3.self_of_nhds
  have h4 := hb4.self_of_nhds
  have h5 := hb5.self_of_nhds
  generalize hT : I.fn .cot (d + e * t) = T at *
  have e1 : f * T * f⁻¹ = T := by field_simp
  have h6 : f ^ 2 + (f * T) ^ 2 ≠ 0 := by
    rw [show f ^ 2 + (f * T) ^ 2 = f ^ 2 * (1 + T ^ 2) by ring]
    exact mul_ne_zero (pow_ne_zero 2 hf) h0
  have hc : ContinuousAt (fun x => a + b * P.pow x n + c * P.pow x (2 * n)) (f * T) :=
    (continuousAt_const.add (continuousAt_const.mul (K.deriv _ _ h3).continuousAt)).add
      (continuousAt_const.mul (K.deriv _ _ h4).continuousAt)
  refine ⟨⟨hb1, ⟨⟨⟨Or.inl hf, ?_⟩, ⟨K.defined_nhds _ _ h3, K.defined_nhds _ _ h4⟩,
    hc.eventually (K.defined_nhds _ _ h5)⟩, ?_⟩⟩, fun Φ h1 => ⟨Or.inl he, ?_⟩⟩
  · have h7 : ContinuousAt (fun x => x * f⁻¹) (f * T) := by fun_prop
    exact h7.eventually (K.defined_nhds _ _
      (show P.powDefined (f * T * f⁻¹) m by rw [e1]; exact h2))
  · have h7 : ContinuousAt (fun x => f ^ 2 + x ^ 2) (f * T) := by fun_prop
    exact (h7.eventually_ne h6).mono fun x h => Or.inl h
  refine ((h1.comp_of_eq t (hd.const_mul f) (by simp only [hT])).const_mul _).neg.congr_deriv ?_
  rw [e1]
  field_simp

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03.hasDerivAt_real_cot_linear Section04_03_09.real_csc_sq_eq_one_add_cot_sq

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_off_all_cuts : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03.hasDerivAt_complex_cot_linear
    Section04_03_09.complex_csc_sq_eq_one_add_cot_sq

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_real_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents

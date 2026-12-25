module

public import OSR.FractionalPower.Functions
public import OSR.Toolkit.RubiProvenance
public import OSR.Rubi.Chapter04.Section04_03_09.StatedRules001To028
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_03.Lemmas
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.9: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section04_07_08.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section04_03_09.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])

theorem Section04_03_09.ne_zero_of_re_ne_zero (x : ℂ) (h : x.re ≠ 0) : x ≠ 0 := by
  intro hz
  exact h (by simp [hz])

end

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:13"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.var "f") (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "x") (.pow (.var "f") (.int (-1)))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.var "p"))) (.pow (.app2 .add (.pow (.var "f") (.int 2)) (.pow (.var "x") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.var "f") (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n", "p", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0)]
  priority := 19047
  description := "RUBI 4.3.9 #13"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:13" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#13"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
| `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents (R : Type) [NontriviallyNormedField R] [CharZero R] [CompleteSpace R] (I : FieldInterpretation R)
    (analytic : ∀ z, I.tanDefined z →
      HasStrictDerivAt I.tan ((1+(I.tan z)^2)) z ∧ 1+(I.tan z)^2 ≠ 0) :
    SubstitutionHolds I "x" rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.body rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.result rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.integrals rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.body (rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.integrals[0]!).2 (rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:R) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have it : I.toInt? (2:R) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have gg := hc _ (show rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions[0]! ∈ rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Condition.Holds,Defined,eval] at gg
  have ge := hc _ (show rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions[2]! ∈ rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Condition.Holds,Defined,eval] at ge
  have gf := hc _ (show rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions[3]! ∈ rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate])
  rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Condition.Holds,Defined,eval] at gf
  rcases hm : I.toInt? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,hm] at ht
  rcases hn : I.toInt? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,hn] at ht
  rcases hp : I.toInt? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,hp] at ht
  have hn2 : I.toInt? (2*env "n") = some (2*kn) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hn]; push_cast; rfl)
  let ang := fun w : R => env "d"+env "e"*w
  let g := fun w : R => env "f"*I.tan (ang w)
  have pole : ∀ᶠ w in 𝓝 t, I.tanDefined (ang w) := by
    filter_upwards [hF] with w hw
    rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,hm,hn,hp,gg,hn2] at hw
    exact hw.1.1
  have normDen (w : R) : env "f"^2+(g w)^2=env "f"^2*(1+(I.tan (ang w))^2) := by dsimp [g]; ring
  have dn (w : R) (pw : I.tanDefined (ang w)) : env "f"^2+(g w)^2≠0 := by
    rw [normDen]
    exact mul_ne_zero (pow_ne_zero _ gf) (analytic _ pw).2
  have cancel (w:R) : g w*(env "f")⁻¹=I.tan (ang w) := by dsimp [g]; field_simp [gf]
  have dz : HasStrictDerivAt ang (env "e") t := by
    simpa [ang] using (((hasStrictDerivAt_id t).const_mul (env "e")).const_add (env "d"))
  have dg : HasStrictDerivAt g _ t := ((analytic _ pole.self_of_nhds).1.comp t dz).const_mul (env "f")
  have nz : env "f"*((1+(I.tan (ang t))^2)*env "e") ≠ 0 :=
    mul_ne_zero gf (mul_ne_zero ((analytic _ pole.self_of_nhds).2) ge)
  have residual : ∀ᶠ u in 𝓝 (g t), Defined I (Function.update env "x" u) (rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.integrals[0]!).2 := by
    rw [← dg.map_nhds_eq nz, eventually_map]
    filter_upwards [hF,pole] with w hw pw
    rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate, Defined, eval, im, it, hm, hn, hp, gg, hn2, gf, cancel, dn w pw] at hw ⊢
    dsimp only [g,ang]
    simp only [mul_eq_zero, gf, false_or]
    tauto
  have kdef : Defined I env (leftFactorOrSelf rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.result) := by rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,ge]
  refine ⟨kdef, ?_,residual,_,dg.hasDerivAt,?_⟩
  · simpa [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,Defined,eval,ang] using pole
  · rnorm [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate,leftFactorOrSelf,eval,im,it,hm,hn,hp,gg,hn2]
    change (I.tan (ang t))^km * _ = _ * (((g t * (env "f")⁻¹)^km * _) * (env "f"^2+(g t)^2)⁻¹) * _
    rw [cancel, normDen]
    have nzT := (analytic _ pole.self_of_nhds).2
    dsimp only [g,ang] at nzT ⊢
    generalize I.tan (env "d"+env "e"*t)=T at nzT ⊢
    field_simp [gf,ge,nzT]

theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.Holds .real := by
  apply rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents ℝ FieldInterpretation.real
  intro z hz
  change Real.cos z ≠0 at hz
  have eq : 1+Real.tan z^2=1/Real.cos z^2 := by
    rw [Real.tan_eq_sin_div_cos]; field_simp [hz]; linear_combination Real.sin_sq_add_cos_sq z
  rw [show FieldInterpretation.real.tan = Real.tan from rfl, eq]
  exact ⟨Real.hasStrictDerivAt_tan hz, one_div_ne_zero (pow_ne_zero _ hz)⟩

theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.Holds .complex := by
  apply rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws_integer_exponents ℂ FieldInterpretation.complex
  intro z hz
  change Complex.cos z ≠0 at hz
  have eq : 1+Complex.tan z^2=1/Complex.cos z^2 := by
    rw [Complex.tan_eq_sin_div_cos]; field_simp [hz]; linear_combination Complex.sin_sq_add_cos_sq z
  rw [show FieldInterpretation.complex.tan = Complex.tan from rfl, eq]
  exact ⟨Complex.hasStrictDerivAt_tan hz, one_div_ne_zero (pow_ne_zero _ hz)⟩

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:1"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13144
  description := "RUBI 4.3.9 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:1" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#1"

/-- integration.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:10"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13554
  description := "RUBI 4.3.9 #10"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:10" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#10"

/-- integration.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:15"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13747
  description := "RUBI 4.3.9 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:15" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#15"

/-- integration.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13802
  description := "RUBI 4.3.9 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:16" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#16"

/-- integration.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:2"
  shape := .antiderivRec; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .cot (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p"))))]
  independent := ["a", "b", "c", "d", "e", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13601
  description := "RUBI 4.3.9 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:2" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#2"

/-- integration.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting with non-degeneracy conditions (numerically checked) -/
def rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate : CalculusRule where
  id := "integration.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate"; legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:9"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.var "c") (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n2")))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "m")) (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app1 .tan (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.var "n")))) (.app2 .mul (.int 2) (.var "p")))))]
  independent := ["a", "b", "c", "d", "e", "m", "n", "n2", "p"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0)]
  priority := 13500
  description := "RUBI 4.3.9 #9"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p:9" "4 Trig functions/4.3 Tangent/4.3.9 trig^m (a+b tan^n+c tan^(2 n))^p.m#9"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p, hxw]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body →
      Complex.cos (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkn, e2p, hxw]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body =
        (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkn, e2p, hxw]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body =
        (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
        (Real.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.real, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧ (k < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkn, hkj, hkp] at h
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hxw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkn, e2p, hxw]
    exact ⟨hTw, hB⟩
  · filter_upwards with w
    simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body =
        (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
        (Complex.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.complex, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧ (mm < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body =
        (Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body →
      Complex.cos (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body =
        (Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ (mm < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.cot (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Real.cot (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p, hx0w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.cot (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Complex.cot (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body →
      Real.cos (env "d" + env "e" * w) ≠ 0 ∧ Real.sin (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.cot (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body =
        (Real.cot (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body →
      Complex.cos (env "d" + env "e" * w) ≠ 0 ∧ Complex.sin (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.tan (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.cot (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body =
        (Complex.cot (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.tan (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.tan (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.tan (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℝ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Real.sin (env "d" + env "e" * w) ≠ 0 ∧ Real.cos (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Real.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Real.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Real.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * w)) ^ k ≠ 0 := by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℝ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.real, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℝ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hkp]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Real.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.real, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Real.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Real.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Real.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals
  intro env hc t hF
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hrel : env "b" ^ 2 - 4 * env "a" * env "c" = 0 := by
    have h := hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul
      (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0))
      (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two] at h
    linear_combination h
  rcases hkM : intValue? (env "m") with _ | mm
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM] at h
  rcases hkn : intValue? (env "n") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn] at h
  rcases hkj : intValue? (env "n2") with _ | j
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj] at h
  rcases hkp : intValue? (env "p") with _ | l
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h
  have hjk : j = 2 * k := by
    have h1 := (intValue?_eq_some_iff _ _).1 hkj
    rw [hn2, (intValue?_eq_some_iff _ _).1 hkn] at h1
    exact_mod_cast h1.symm
  have e2p : intValue? (2 * env "p") = some (2 * l) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkp]; push_cast; ring)
  have hW0 : (l < 0 → env "c" ≠ 0) ∧ (4 : ℂ) ^ l ≠ 0 ∧ env "c" ^ l ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p")))
      (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate])
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, hkp] using h
  obtain ⟨hWc, h4l, hcl⟩ := hW0
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body →
      Complex.sin (env "d" + env "e" * w) ≠ 0 ∧ Complex.cos (env "d" + env "e" * w) ≠ 0 ∧
          (mm < 0 → Complex.tan (env "d" + env "e" * w) ≠ 0) ∧
          (k < 0 → Complex.cot (env "d" + env "e" * w) ≠ 0) ∧
          (l < 0 → env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j ≠ 0) := by
    intro w h
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp] at h ⊢
    tauto
  have hsq : ∀ w, (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k) ^ 2 =
      4 * env "c" *
          (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
          (Complex.cot (env "d" + env "e" * w)) ^ j) := by
    intro w
    rw [hjk, mul_comm (2 : ℤ) k, zpow_mul]
    simp only [zpow_two]
    linear_combination hrel
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    obtain ⟨hx0w, hx1w, hMw, hTw, hQw⟩ := hD w hw
    have hB : 2 * l < 0 → env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * w)) ^ k ≠ 0 :=
        by
      intro hl h0
      have := hsq w
      rw [h0] at this
      exact hQw (by omega) (by
        have h4 : (4 : ℂ) * env "c" ≠ 0 := mul_ne_zero (by norm_num) (hWc (by omega))
        have : 4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * w)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * w)) ^ j) = 0 := by rw [← this]; ring
        exact (mul_eq_zero.mp this).resolve_left h4)
    simp [Defined, eval, FieldInterpretation.complex, hkM, hkn, e2p, hx0w, hx1w] at hB ⊢
    tauto
  · filter_upwards with w
    simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp, h4l, hcl]
    exact hWc
  · simp only [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkM, hkn, e2p]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result) =
        fun w => ((4 : ℂ) ^ l * env "c" ^ l)⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hkp]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body =
        (Complex.tan (env "d" + env "e" * t)) ^ mm *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j) ^ l := by
      simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, eval, FieldInterpretation.complex, hkM, hkn, hkj, hkp]
    rw [hfun, hEF]
    refine (hΦ'.const_mul _).congr_deriv ?_
    have hX : (env "b" + 2 * env "c" * (Complex.cot (env "d" + env "e" * t)) ^ k) ^ (2 * l) =
        (4 * env "c" *
            (env "a" + env "b" * (Complex.cot (env "d" + env "e" * t)) ^ k + env "c" *
            (Complex.cot (env "d" + env "e" * t)) ^ j)) ^ l := by
      rw [zpow_mul, ← hsq t]
      norm_cast
    rw [hX, mul_zpow, mul_zpow]
    field_simp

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

theorem Section04_03_09.real_pow_two_mul (u p : ℝ) (h : PowerExtension.real.powDefined u p) :
    PowerExtension.real.pow u (2 * p) = PowerExtension.real.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  rcases h with h | ⟨h, k, rfl⟩
  · rw [two_mul, Real.rpow_add h, pow_two]
  · rw [show (2 : ℝ) * k = ((2 * k : ℤ) : ℝ) by push_cast; ring, Real.rpow_intCast,
      Real.rpow_intCast, two_mul, zpow_add₀ h, pow_two]

theorem Section04_03_09.real_csc_sq_eq_one_add_cot_sq (z : ℝ) (h : FieldInterpretation.real.fnDefined .cot z) :
    1 + FieldInterpretation.real.fn .cot z ^ 2 ≠ 0 ∧ FieldInterpretation.real.fn .csc z ^ 2 = 1 + FieldInterpretation.real.fn .cot z ^ 2 := by
  have h3 := Toolkit.real_csc_sq_eq_one_add_cot_sq z h
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.real_trig_quotients.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

theorem Section04_03_09.complex_pow_two_mul (u p : ℂ) (h : PowerExtension.complex.powDefined u p) :
    PowerExtension.complex.pow u (2 * p) = PowerExtension.complex.pow u p ^ 2 := by
  change u ^ (2 * p) = (u ^ p) ^ 2
  exact_mod_cast Complex.cpow_nat_mul u 2 p

theorem Section04_03_09.complex_csc_sq_eq_one_add_cot_sq (z : ℂ) (h : FieldInterpretation.complex.fnDefined .cot z) :
    1 + FieldInterpretation.complex.fn .cot z ^ 2 ≠ 0 ∧ FieldInterpretation.complex.fn .csc z ^ 2 = 1 + FieldInterpretation.complex.fn
      .cot z ^ 2 := by
  have h3 := Toolkit.complex_csc_sq_eq_one_add_cot_sq z h
  refine ⟨?_, h3⟩
  rw [← h3, Toolkit.complex_trig_quotients.2.2.1]
  exact pow_ne_zero 2 (inv_ne_zero h)

/-- 4.3.9 #1: rewriting as another integral. -/
theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.conditions
      rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.body
      rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_real : rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_complex : rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

/-- 4.3.9 #2: rewriting as another integral. -/
theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.conditions
      rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.body
      rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env
    "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_real : rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_complex : rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

/-- 4.3.9 #9: rewriting as another integral. -/
theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions
      rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
      rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

/-- 4.3.9 #10: rewriting as another integral. -/
theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions
      rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
      rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

omit [CharZero 𝕜] in
/-- 4.3.9 #13: rewriting as another integral. -/
theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t)
    (one_tan : ∀ z, I.tanDefined z → 1 + I.tan z ^ 2 ≠ 0 ∧ I.fn .sec z ^ 2 = 1 + I.tan z ^ 2) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.conditions
      rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.body
      rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.result rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.integrals
        rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, he, hf⟩ := hcs
  have hb1 : ∀ᶠ x in 𝓝 t, I.tanDefined (d + e * x) := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) m := by tauto
  have hb3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.tan (d + e * x)) n := by tauto
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (f * I.tan (d + e * x)) (2 * n) := by tauto
  have hb5 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (f * I.tan (d + e * x)) n +
      c * P.pow (f * I.tan (d + e * x)) (2 * n)) p := by tauto
  have hd := tand d e t hb1.self_of_nhds
  have h0 := (one_tan _ hb1.self_of_nhds).1
  have h2 := hb2.self_of_nhds
  have h3 := hb3.self_of_nhds
  have h4 := hb4.self_of_nhds
  have h5 := hb5.self_of_nhds
  generalize hT : I.tan (d + e * t) = T at *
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
  refine ((h1.comp_of_eq t (hd.const_mul f) (by simp only [hT])).const_mul _).congr_deriv ?_
  rw [e1]
  field_simp

theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_real : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear Section04_03.real_sec_sq_eq_one_add_tan_sq

theorem rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_complex : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear
    Section04_03.complex_sec_sq_eq_one_add_tan_sq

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

theorem rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03.hasDerivAt_complex_cot_linear
    Section04_03_09.complex_csc_sq_eq_one_add_cot_sq

/-- 4.3.9 #15: rewriting as another integral. -/
theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.conditions
      rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.body
      rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.result rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.tan (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.tan (d + e * x)) n +
      c * P.pow (I.tan (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.tan (d + e * x)) n ≠ 0 := (hb1.and hb2).mono fun x h
    h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.tan (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

/-- 4.3.9 #16: rewriting as another integral. -/
theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (dbl : ∀ u p, P.powDefined u p → P.pow u (2 * p) = P.pow u p ^ 2) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.conditions
      rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.body
      rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.result rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "n2" = n2, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hz, ⟨k, hk⟩, ⟨h4, hcp⟩, hn4, hnc⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  have hc0 := K.ne_zero _ _ hcp
  have hb1 : ∀ᶠ x in 𝓝 t, P.powDefined (I.fn .cot (d + e * x)) n := by tauto
  have hb2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * P.pow (I.fn .cot (d + e * x)) n +
      c * P.pow (I.fn .cot (d + e * x)) (2 * n)) k := by tauto
  have h40 : (4 : 𝕜) ≠ 0 := by norm_num
  have e1 (X : 𝕜) : a + b * X + c * X ^ 2 = (b + 2 * c * X) ^ 2 * (4 * c)⁻¹ := by
    field_simp
    linear_combination -hz
  have e2 : (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hb3 : ∀ᶠ x in 𝓝 t, b + 2 * c * P.pow (I.fn .cot (d + e * x)) n ≠ 0 := (hb1.and hb2).mono
    fun x h h0 => by
    refine K.ne_zero _ _ h.2 ?_
    rw [dbl _ _ h.1, e1, h0]
    simp
  have hb4 : ∀ᶠ x in 𝓝 t, P.powDefined (b + 2 * c * P.pow (I.fn .cot (d + e * x)) n) (2 * k) :=
    hb3.mono fun x h => by rw [e2]; exact K.int_defined _ _ h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  rw [dbl _ _ hb1.self_of_nhds, e1, e2]
  have h3 := hb3.self_of_nhds
  simp only [K.pow_int, mul_zpow, inv_zpow, zpow_mul]
  norm_cast
  ring

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_03_09.real_pow_two_mul

theorem rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate.HoldsForAllExponents .complex :=
  rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section04_03_09.complex_pow_two_mul

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.x rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.conditions rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.body rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.result
      rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.integrals rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.var (m := "f") (by decide) (by decide)) (.inv K (.var (m
      := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "f", I.tan u, one_ne_zero, h0f, (A.tan_eq u ▸ mul_ne_zero hsin
      (inv_ne_zero hcos)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * I.tan u) (env "f" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "f" * I.tan u) "x" = env "f" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .tan (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * I.tan u := congrArg (fun w => env
      "f" * I.tan w) hφ
    have fx : Function.update env "x" (env "f" * I.tan u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.sin hφ).trans (by
          rw [A.sin_eq_tan_mul_cos _ hcos]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (.app2
      _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var
      (by decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm))
      (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.hasIntegerValue_variable (m := "m") hm (by
      decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m := "f") K (by decide)) q1) (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution .real :=
  rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution .complex :=
  rubi04_03_09Rule007SinPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.x rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.conditions rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.body rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.result
      rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.integrals rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.mul (.int (-1)) (.var (m := "f") (by decide) (by decide)))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    have hsin : I.sin u ≠ 0 := fr.sin_ne_zero_of_cot_occurs A (by decide) hF
    refine ⟨hsin, hsin, 1, env "f", (I.fn .cot) u, one_ne_zero, h0f, (A.cot_eq u ▸ mul_ne_zero hcos
      (inv_ne_zero hsin)), rfl, fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * (I.fn .cot) u) (env "f" * (I.fn .cot) u) (one_mul _)
    have hy : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = env "f" * (I.fn .cot) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .cot (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * (I.fn .cot) u := congrArg (fun w
      => env "f" * (I.fn .cot) w) hφ
    have fx : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = N.monomial 0 1 0 1 :=
      (Function.update_self ..).trans (by simp [MonomialBases.monomial, ha, hb, ht, mul_comm])
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * (I.fn .cot) u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 1 := (congrArg I.cos hφ).trans (by
          rw [A.cos_eq_cot_mul_sin _ hsin]
          simp [MonomialBases.monomial, hc', ht, mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.div_factor_left (.mul_power_left (m := "m") K vcos hm (.of_equalValues (.pow (.app2 _ (.app2
      _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var
      (by decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm))
      (.var_of_eq (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.var fx) (S.hasIntegerValue_variable (m := "m") hm (by
      decide)))) (.pow K (.pow K (.add_square_var K hy (S.square (m := "f") K (by decide)) q1) (.add
      (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by ring)) (.lit 1))) (.lit (-1)))) (by
      ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution .real :=
  rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution .complex :=
  rubi04_03_09Rule008CosPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.x rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.conditions rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.body rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.result
      rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.integrals rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.pow_int (z := 2 * jm + 1) K (.var (m := "f") (by decide)
      (by decide)) h0f (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hcos, hcos, 1, env "f", 1, one_ne_zero, h0f, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (2 * jm + 2 : ℤ) = (env "f" ^ (2 * jm + 1 : ℤ)) * env "f" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_add₀ h0f]
          congr 1
          ring)
      ]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * I.tan u) (env "f" * I.tan u) (one_mul _)
    have hy : Function.update env "x" (env "f" * I.tan u) "x" = env "f" * I.tan u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .tan (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * I.tan u := congrArg (fun w => env
      "f" * I.tan w) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * I.tan u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vcos hm (.of_equalValues (.pow (.app2 _ (.app2 _
      (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by
      decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (.var_of_eq
      (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square
      (m := "f") K (by decide)) q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by
      ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution .real :=
  rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution .complex :=
  rubi04_03_09Rule011CosPowerTimesPowerOfTrinomialInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.x rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.conditions rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.body rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.result
      rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.integrals rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cot A) fun env hc => by
    have h0e : env "e" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 5) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have h0m : env "m" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "d") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0e one_ne_zero .one (.mul (.mul (.int (-1)) (.pow_int (z := 2 * jm + 1) K (.var (m :=
      "f") (by decide) (by decide)) h0f (.add (.var (m := "m") (by decide) (by decide)) (.int 1)) (by
          rw [hm]
          push_cast
          ring)))
      (.inv K (.var (m := "e") (by decide) (by decide)) h0e))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "f") (by decide) (by decide)) h0f _, fun v hF =>
      ?_⟩
    set u := env "d" + env "e" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "m" (by decide) hF
    refine ⟨hsin, hsin, 1, env "f", 1, one_ne_zero, h0f, one_ne_zero, by rw [zpow_zero, zpow_zero],
      fun N ha hb hc' ht hφ => ⟨0, 2 * jm + 2, ?_, ?_⟩⟩
    · rw [ha, show N.b ^ (2 * jm + 2 : ℤ) = (env "f" ^ (2 * jm + 1 : ℤ)) * env "f" ^ (1 : ℤ) from
      (by
          rw [hb, ← zpow_add₀ h0f]
          congr 1
          ring)
      ]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "f" * (I.fn .cot) u) (env "f" * (I.fn .cot) u) (one_mul _)
    have hy : Function.update env "x" (env "f" * (I.fn .cot) u) "x" = env "f" * (I.fn .cot) u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "f") (.app1 .cot (.app2 .add
      (.var "d") (.app2 .mul (.var "e") (.var "x"))))) = env "f" * (I.fn .cot) u := congrArg (fun w
      => env "f" * (I.fn .cot) w) hφ
    have hq := (TrigPair.cot (P := P) A).square u hsin
    rw [← hc'] at hq
    have q1 : env "f" ^ 2 + (env "f" * (I.fn .cot) u) ^ 2 = N.monomial 0 2 (-2) 0 := N.eq_monomial_of_exponents (by
          rw [hb]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "d") (.app2
      .mul (.var "e") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsin hm (.of_equalValues (.pow (.app2 _ (.app2 _
      (S.var (by decide)) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (S.var (by
      decide)) (by decide)))) (.app2 _ (S.var (by decide)) (.pow (.expression_to_variable (hT.trans hy.symm)) (.var_of_eq
      (hc _ (List.mem_of_getElem? (i := 0) rfl)) (by decide) rfl ⟨trivial, trivial⟩ rfl) (by
      decide)))) (S.var (by decide)) (by decide)))) (.pow K (.pow K (.add_square_var K hy (S.square
      (m := "f") K (by decide)) q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by decide)) (jm) (by
      ring)) (.lit 1))) (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution .real :=
  rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution .complex :=
  rubi04_03_09Rule012SinPowerTimesPowerOfTrinomialInCotSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting_holds_complex_integer_exponents : rubi04_03_09Rule001PowerOfTrinomialInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting, rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting_holds_complex : rubi04_03_09Rule001PowerOfTrinomialInTanRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting, rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting_holds_real : rubi04_03_09Rule001PowerOfTrinomialInTanRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting, rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule001PowerOfTrinomialInTanRewriting_holds_real_integer_exponents : rubi04_03_09Rule001PowerOfTrinomialInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting, rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule001PowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule001PowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting_holds_complex_integer_exponents : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting_holds_complex : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting_holds_real : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting_holds_real_integer_exponents : rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule016CotPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex_integer_exponents : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution, rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution_holds_complex : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution, rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution_holds_real : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution, rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution_holds_real_integer_exponents : rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitution, rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule019TanPowerTimesPowerOfTrinomialInTanSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_complex : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_real : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution_holds_real_integer_exponents : rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate) rfl []
    (by simp [rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitution, rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate]) (by simp)
    rubi04_03_09Rule020CotPowerTimesPowerOfTrinomialInCotSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting_holds_complex_integer_exponents : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting_holds_complex : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting_holds_real : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting_holds_real_integer_exponents : rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule021CotPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_complex : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_real : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting_holds_real_integer_exponents : rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting, rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule022TanPowerTimesPowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting_holds_complex_integer_exponents : rubi04_03_09Rule002PowerOfTrinomialInCotRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting, rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting_holds_complex : rubi04_03_09Rule002PowerOfTrinomialInCotRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting, rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting_holds_real : rubi04_03_09Rule002PowerOfTrinomialInCotRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting, rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule002PowerOfTrinomialInCotRewriting_holds_real_integer_exponents : rubi04_03_09Rule002PowerOfTrinomialInCotRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting, rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule002PowerOfTrinomialInCotRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule002PowerOfTrinomialInCotRewritingNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting_holds_complex_integer_exponents : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting_holds_complex : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.complex] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting_holds_real : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h1
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real

theorem OSR.Rubi.rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting_holds_real_integer_exponents : rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate) rfl [(.ne (.app2 .mul (.pow (.int 4) (.var "p")) (.pow (.var "c") (.var "p"))) (.int 0))]
    (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting, rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h1 := h (.int (.var "p")) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      have h3 := h (.ne (.var "p") (.int 0)) (by simp [rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewriting])
      obtain ⟨-, n1, h1⟩ := h1
      replace h1 := (intValue?_eq_some_iff _ _).1 h1
      norm_num [OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h1
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, OSR.Calculus.intValue?_intCast, OSR.Calculus.intValue?_intCast_add_one, OSR.Calculus.rpow_intCast_add_one, OSR.Calculus.cpow_intCast_add_one, OSR.Calculus.exists_intCast_add_one, OSR.Calculus.intValue?_ofNat_mul, Calculus.exists_int_eq_ofNat_mul, OSR.Calculus.rpow_ofNat_mul, OSR.Calculus.cpow_ofNat_mul, Real.rpow_intCast, Complex.cpow_intCast, h1, FieldInterpretation.real] at h0 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact zpow_ne_zero _ (by assumption)
        | exact zpow_ne_zero _ (by norm_num)
        | exact ⟨_, rfl⟩
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_03_09Rule015TanPowerTimesPowerOfTrinomialInTanRewritingNondegenerate_holds_real_integer_exponents

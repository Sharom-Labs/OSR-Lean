module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
public import OSR.Toolkit.BinomialConditions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate : CalculusRule := { rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm with
  id := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.id ++ "Nondegenerate"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int (2)))) (.app2 .mul (.var "a") (.pow (.var "d") (.int (2))))) (.int (0)), .eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int (2)) (.var "p"))) (.int (2))) (.int (0))] ++ [.ne _root_.OSR.Toolkit.bTimesCTimesN (.int 0)] }

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents (I : FieldInterpretation K) : AntiderivativeHoldsUnderConditions I "x"
    rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env guards t source
  have two : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have neg : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have coeff : env "b" * env "c" ^ 2 + env "a" * env "d" ^ 2 = 0 := by
    have H := (guards (rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions[0]!) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])).2.2
    simpa [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,eval,two] using H
  have balance : env "n" + 2 * env "p" + 2 = 0 := by
    have H := (guards (rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.conditions[1]!) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])).2.2
    simpa [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,eval] using H
  let D := env "b" * env "c" * env "n"
  have dn : D ≠ 0 := by
    have H := (guards (.ne _root_.OSR.Toolkit.bTimesCTimesN (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate])).2.2
    simpa [D,eval] using H
  rcases hn : I.toInt? (env "n") with _|n
  · have H := source.self_of_nhds
    simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,Defined,eval,hn] at H
  rcases hp : I.toInt? (env "p") with _|p
  · have H := source.self_of_nhds
    simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,Defined,eval,hp] at H
  have vn := (I.toInt?_eq _ _).1 hn
  have vp := (I.toInt?_eq _ _).1 hp
  have nz : n ≠ 0 := by
    rintro rfl
    simp [D,vn] at dn
  have hp1 : I.toInt? (env "p"+1) = some (p+1) :=
    (I.toInt?_eq _ _).2 (by rw [vp]; push_cast; ring)
  let L (w:K) := env "c" + env "d"*w
  let Q (w:K) := env "a" + env "b"*w^2
  have dom (w:K) (h:Defined I (Function.update env "x" w) rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.body) :
      (n<0 → L w ≠ 0) ∧ (p<0 → Q w ≠ 0) := by
    simpa [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,Defined,eval,hn,hp,two,L,Q] using h
  obtain ⟨hl,hq⟩ := dom t source.self_of_nhds
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    obtain ⟨lz,qz⟩ := dom z hz
    have q1 (h:p+1<0) := qz (by omega : p<0)
    simpa [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,Defined,eval,two,neg,hn,hp1,L,Q,D] using
      (show ((n<0 → L z ≠ 0) ∧ (p+1<0 → Q z ≠ 0)) ∧ D≠0 from ⟨⟨lz,q1⟩,dn⟩)
  · have dl : HasDerivAt L (env "d") t := by
      simpa [L] using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
    have dq : HasDerivAt Q (env "b"*(2*t)) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (env "b")).const_add (env "a") using 1
      norm_num
    have ok : L t ≠ 0 ∨ 0≤n := by by_cases h : n<0 <;> first | exact Or.inl (hl h) | exact Or.inr (by omega)
    have dlpow := (hasDerivAt_zpow n (L t) ok).comp t dl
    have dqpow := Toolkit.hasDerivAt_zpow_succ dq p hq
    have lstep : L t^n = L t^(n-1)*L t := by
      have := Toolkit.zpow_succ_eq_mul (L t) (n-1) (fun h => hl (by omega))
      simpa using this
    have qstep := Toolkit.zpow_succ_eq_mul (Q t) p hq
    have der := (((dlpow.const_mul (-env "d")).mul dqpow).mul_const D⁻¹)
    have target : HasDerivAt (fun z => -env "d" * L z^n * Q z^(p+1) * D⁻¹)
        (L t^n * Q t^p) t := by
      apply der.congr_deriv
      apply (mul_inv_eq_iff_eq_mul₀ dn).2
      simp only [Function.comp_apply,lstep,qstep,←vn,←vp]
      dsimp only [L,Q,D]
      linear_combination -(env "n")*((env "c"+env "d"*t)^(n-1))*
        ((env "a"+env "b"*t^2)^p)*coeff - (env "b"*env "d"*t*(env "c"+env "d"*t))*
        ((env "c"+env "d"*t)^(n-1))*((env "a"+env "b"*t^2)^p)*balance
    simpa [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate,rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm,eval,two,neg,hn,hp,hp1,L,Q,D] using target

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .real := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.Holds .complex := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus

/-- `rubi1127r20` with the conditions `b ≠ 0` and `n + 2 p + 1 ≠ 0`. -/
def rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0),
    .int (.app2 .add (.var "n") (.var "p")),
    .gt (.app2 .add (.var "n") (.var "p")) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne
      (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.7 #20: lowering `n` by 1. -/
theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hi1, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t) (n + (-1)) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : n + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_07Rule009LinearPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.7 #10: the integral has one term when `b c^2 + a d^2 = 0` and `n + 2 p + 2 = 0`. -/
theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.conditions
      rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.body
      rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, hn, ⟨hb, hc⟩, hn0⟩ := hcs
  obtain ⟨hL, hA⟩ := hF
  have hL0 := K.ne_zero _ _ hL.self_of_nhds
  have hA0 := K.ne_zero _ _ hA.self_of_nhds
  have hAi := hA.mono fun x h => K.defined_add_one h
  refine ⟨⟨⟨hL, hAi⟩, Or.inl ⟨⟨hb, hc⟩, hn0⟩⟩, ?_⟩
  refine ((((K.hasDerivAt_affine_pow_div hL.self_of_nhds).const_mul d).mul
    (Toolkit.hasDerivAt_pow_even_quadratic K hAi.self_of_nhds)).mul_const _).neg.congr_deriv ?_
  rw [K.pow_add_one p hA0]
  have key : -(d * (n * d * (a + b * t ^ 2) + 2 * (p + 1) * b * t * (c + d * t))) =
      b * c * n * (c + d * t) := by
    linear_combination -d * b * t * (c + d * t) * hn - n * hrel
  generalize P.pow (c + d * t) n = X
  generalize P.pow (a + b * t ^ 2) p = U
  trans X * U * -(d * (n * d * (a + b * t ^ 2) + 2 * (p + 1) * b * t * (c + d * t))) /
      (b * c * n * (c + d * t))
  · generalize hz : a + b * t ^ 2 = z at hA0 ⊢
    generalize hw : c + d * t = w at hL0 ⊢
    field_simp
  · rw [key]
    generalize c + d * t = w at hL0 ⊢
    field_simp

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex_integer_exponents : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.int 0))]
    (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_complex : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.int 0))]
    (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.int 0))]
    (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm_holds_real_integer_exponents : rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.int 0))]
    (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm, rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .mul (.var "b") (.pow (.var "c") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "d") (.int 2)))) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "n") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h2 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_02_07Rule010LinearPowerTimesQuadraticBinomialPowerClosedFormNondegenerate_holds_real_integer_exponents

module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules004To005WithPowersOfSin
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04_01_01_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem Section04_01_01_01.rule005_applies_with_nonzero_integrand_complex :
    ∃ (env : String → ℂ) (t : ℂ), (∀ c ∈ rubi04_01_01_01Rule005SinClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.complex env) ∧
      (∀ᶠ u in 𝓝 t, Defined FieldInterpretation.complex (Function.update env "x" u) rubi04_01_01_01Rule005SinClosedForm.body) ∧
      eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule005SinClosedForm.body ≠ 0 := by
  let env : String → ℂ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.sin_rule_integrand_defined_everywhere _ _),?_⟩
  · simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,env,Condition.Holds,Defined,eval]
  · simp [rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.complex,read,env,← div_eq_mul_inv]

end

section
open OSR OSR.Calculus

def rubi04_01_01_01Rule003SinPowerReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule003SinPowerReduction with
  id := rubi04_01_01_01Rule003SinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule003SinPowerReduction.conditions[0]! ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule003SinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : 1 < k := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(-1:ℝ)) = some (k+(-1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(-2:ℝ)) = some (k+(-2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule003SinPowerReduction.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n" ≠ 0 := by rw [en]; exact_mod_cast (show k ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule003SinPowerReduction.integrals[0]! ∈ rubi04_01_01_01Rule003SinPowerReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule003SinPowerReduction,rubi04_01_01_01Rule003SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+(-1)) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b"))).mul powU).mul_const ((env "d"*env "n")⁻¹))
    have ans := explicit.add (slope.const_mul ((env "b"^2*(env "n"+(-1))*(env "n")⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have step1 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-2)) (by intro h; omega)
      have step2 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+(-1)) (by intro h; omega)
      rw [show k+(-2)+1 = k+(-1) by omega] at step1
      rw [show k+(-1)+1 = k by omega] at step2
      rw [show k+(-1)-1=k+(-2) by omega]
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_01_01Rule002SinSquaredClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2"
  shape := .antideriv; x := "x"
  body := (.pow (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.var "x")) (.pow (.int 2) (.int (-1)))))) (.int 2))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.app2 .mul (.int (-1)) (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "c")) (.app2 .mul (.var "d") (.var "x"))))) (.pow (.app2 .mul (.int 2) (.var "d")) (.int (-1)))))
  independent := ["c", "d"]
  conditions := [.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)]
  priority := 12805
  description := "RUBI 4.1.1.1 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n:2" "4 Trig functions/4.1 Sine/4.1.1.1 (a+b sin)^n.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.Holds .real := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.real "x" rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.conditions rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.real (Function.update env "x" w) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result) =
        fun w => w * 2⁻¹ + -Real.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hE : eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body =
        Real.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Real.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Real.cos_two_mul, Real.cos_sq']
    field_simp
    ring

theorem rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.Holds .complex := by
  show AntiderivativeHoldsUnderConditions FieldInterpretation.complex "x" rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.conditions rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result
  intro env hc t _
  have hd : env "d" ≠ 0 := by
    have h := hc (.ne (.app2 .mul (.int 2) (.var "d")) (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  refine ⟨?_, ?_⟩
  · filter_upwards with w
    simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, hd]
  · have hfun : (fun w => eval FieldInterpretation.complex (Function.update env "x" w)
        rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.result) =
        fun w => w * 2⁻¹ + -Complex.sin (2 * env "c" + env "d" * w) * (2 * env "d")⁻¹ := by
      funext w; simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one]
    have hE : eval FieldInterpretation.complex (Function.update env "x" t) rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate.body =
        Complex.sin (env "c" + env "d" * t * 2⁻¹) ^ 2 := by
      simp [rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate, eval, FieldInterpretation.complex, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two]
    rw [hfun, hE]
    refine (((hasDerivAt_id t).mul_const 2⁻¹).add
      (((Complex.hasDerivAt_sin _).comp t (hasDerivAt_const_add_mul_variable _ _ t)).neg.mul_const _)).congr_deriv ?_
    have h2 : 2 * env "c" + env "d" * t = 2 * (env "c" + env "d" * t * 2⁻¹) := by ring
    rw [h2, Complex.cos_two_mul, Complex.cos_sq']
    field_simp
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_01_01Rule019PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule026PowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction
  _root_.OSR.Rubi.rubi04_01_01_01Rule034PowerOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.1.1 #3: lowering `n` by 2. -/
theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule003SinPowerReductionNondegenerate.conditions
      rubi04_01_01_01Rule003SinPowerReductionNondegenerate.body
      rubi04_01_01_01Rule003SinPowerReductionNondegenerate.result rubi04_01_01_01Rule003SinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule003SinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬n = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v))
    hb1m.self_of_nhds (hs.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  field_simp
  subst hz1
  clear hn1 hg1 hb10 hl1
  grind

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_complex : rubi04_01_01_01Rule003SinPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_01_01Rule001SinPowerSubstitution.x rubi04_01_01_01Rule001SinPowerSubstitution.conditions rubi04_01_01_01Rule001SinPowerSubstitution.body rubi04_01_01_01Rule001SinPowerSubstitution.result
      rubi04_01_01_01Rule001SinPowerSubstitution.integrals rubi04_01_01_01Rule001SinPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0d : env "d" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "c") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0d one_ne_zero .one (.mul (.int (-1)) (.inv K (.var (m := "d") (by decide) (by
      decide)) h0d))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "c" + env "d" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.cos u) (I.cos u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.cos u) "x" = I.cos u := (Function.update_self
      ..).trans (one_mul _)
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - I.cos u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "c") (.app2
      .mul (.var "d") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.monomial_pow_div_factor (m := "n") K vsin hn (.pow K (.sub_square_var K hy ⟨trivial,
      Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit
      1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitution .real :=
  rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_01_01Rule001SinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_01_01Rule001SinPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule001SinPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_complex : rubi04_01_01_01Rule003SinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_real : rubi04_01_01_01Rule003SinPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_01Rule003SinPowerReduction_holds_real_integer_exponents : rubi04_01_01_01Rule003SinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule003SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule003SinPowerReduction, rubi04_01_01_01Rule003SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule003SinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule002SinSquaredClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm, rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule002SinSquaredClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule002SinSquaredClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.int 2) (.var "d")) (.int 0))]
    (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm, rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.var "d") (.int 0)) (by simp [rubi04_01_01_01Rule002SinSquaredClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_01_01Rule002SinSquaredClosedFormNondegenerate_holds_real_integer_exponents

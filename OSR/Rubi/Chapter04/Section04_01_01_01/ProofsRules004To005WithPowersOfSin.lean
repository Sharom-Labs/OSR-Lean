module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_01_01.RuleLemmas
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology

def rubi04_01_01_01Rule005SinClosedFormNondegenerate : CalculusRule := {rubi04_01_01_01Rule005SinClosedForm with
  id := rubi04_01_01_01Rule005SinClosedForm.id ++ "Nondegenerate"
  conditions := [] ++ [.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)]}

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule005SinClosedFormNondegenerate.Holds .real := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.result_defined_iff_d_ne_zero FieldInterpretation.real env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℝ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (du.sin).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.real,read]
  have angle : env "c" + (Real.pi : ℝ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+Real.pi/2 := by ring
  rw [angle,Real.sin_add_pi_div_two]
  convert der using 1
  field_simp [hd]

theorem Section04_01_01_01.rule005_applies_with_nonzero_integrand_real :
    ∃ (env : String → ℝ) (t : ℝ), (∀ c ∈ rubi04_01_01_01Rule005SinClosedFormNondegenerate.conditions, c.Holds FieldInterpretation.real env) ∧
      (∀ᶠ u in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" u) rubi04_01_01_01Rule005SinClosedForm.body) ∧
      eval FieldInterpretation.real (Function.update env "x" t) rubi04_01_01_01Rule005SinClosedForm.body ≠ 0 := by
  let env : String → ℝ := fun n => if n="d" then 1 else 0
  have read : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  refine ⟨env,0,?_,.of_forall (Toolkit.sin_rule_integrand_defined_everywhere _ _),?_⟩
  · simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,env,Condition.Holds,Defined,eval]
  · simp [rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.real,read,env,← div_eq_mul_inv]

theorem rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_complex_integer_exponents : rubi04_01_01_01Rule005SinClosedFormNondegenerate.Holds .complex := by
  intro env guards t _
  have hd : env "d" ≠ 0 := by
    simpa [eval] using (guards (.ne (_root_.OSR.Toolkit.variableExpression "d") (_root_.OSR.Toolkit.integerExpression 0)) (by simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm])).2.2
  refine ⟨.of_forall (fun u => (Toolkit.result_defined_iff_d_ne_zero FieldInterpretation.complex env u).mpr hd),?_⟩
  have du : HasDerivAt (fun x : ℂ => env "c" + env "d"*x) (env "d") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have der := (((Complex.hasDerivAt_sin _).comp t du)).mul_const ((env "d")⁻¹)
  have read : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp [rubi04_01_01_01Rule005SinClosedFormNondegenerate,rubi04_01_01_01Rule005SinClosedForm,eval,FieldInterpretation.complex,read]
  have angle : env "c" + (Real.pi : ℂ) * 2⁻¹ + env "d"*t = (env "c"+env "d"*t)+(Real.pi : ℂ)/2 := by ring
  rw [angle,Complex.sin_add_pi_div_two]
  exact der.congr_deriv (by rw [mul_assoc, mul_inv_cancel₀ hd, mul_one])

end

section
open OSR OSR.Calculus

def rubi04_01_01_01Rule004SinPowerReductionNondegenerate : CalculusRule := { rubi04_01_01_01Rule004SinPowerReduction with
  id := rubi04_01_01_01Rule004SinPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | k
  · have hs := source.self_of_nhds
    simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound := gs _ (show rubi04_01_01_01Rule004SinPowerReduction.conditions[0]! ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
  norm_num [rubi04_01_01_01Rule004SinPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bound
  have hk : k < -1 := by exact_mod_cast bound
  have hd := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
  norm_num [Condition.Holds, Defined, eval, FieldInterpretation.real] at hd
  have hk1 : intValue? (env "n"+(1:ℝ)) = some (k+(1)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hk2 : intValue? (env "n"+(2:ℝ)) = some (k+(2)) :=
    (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_01_01Rule004SinPowerReduction.body) :
      k<0 → (env "b" * Real.sin (env "c" + env "d"*v)) ≠ 0 := by
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact fun h => mul_ne_zero (src h).1 (src h).2
  have kn : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show k+1 ≠ 0 by omega)
  have bn := left_ne_zero_of_mul (point t source.self_of_nhds (by omega))
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_01_01Rule004SinPowerReduction.integrals[0]! ∈ rubi04_01_01_01Rule004SinPowerReductionNondegenerate.integrals by simp [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate])
    norm_num [rubi04_01_01_01Rule004SinPowerReduction,rubi04_01_01_01Rule004SinPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hk1,hk2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := phase.cos
    have si := phase.sin
    have u := si.const_mul (env "b")
    have powU := (hasDerivAt_zpow (k+1) (env "b" * Real.sin (env "c" + env "d"*t)) (Or.inl (point t source.self_of_nhds (by omega)))).comp t u
    have explicit := ((co.mul powU).mul_const ((env "b"*env "d"*(env "n"+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n"+2)*(env "b"^2*(env "n"+1))⁻¹)))
    convert ans using 1
    · funext v
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      have nz := point t source.self_of_nhds (by omega)
      have step1 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) k (fun _ => nz)
      have step2 := Toolkit.zpow_succ_eq_mul (env "b" * Real.sin (env "c" + env "d"*t)) (k+1) (fun _ => nz)
      rw [show k+1+1=k+2 by omega] at step2
      simp only [add_sub_cancel_right] at *
      simp only [step2,step1]
      rw [←en]
      field_simp
      ring_nf at *
      grind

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

/-- 4.1.1.1 #4: raising `n` by 2. -/
theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule004SinPowerReductionNondegenerate.conditions
      rubi04_01_01_01Rule004SinPowerReductionNondegenerate.body
      rubi04_01_01_01Rule004SinPowerReductionNondegenerate.result rubi04_01_01_01Rule004SinPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule004SinPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hl1, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((hc.mul (K.hasDerivAt_comp_div (f := fun v => b * I.sin (c + d * v)) hb1p.self_of_nhds
    (hs.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10, K.pow_add_two _ hb10]
  generalize P.pow (b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : b * sn = z1 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn1 hg1 hg2 hg3 hb10 hl1
  grind

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_complex : rubi04_01_01_01Rule004SinPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_complex : rubi04_01_01_01Rule004SinPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_real : rubi04_01_01_01Rule004SinPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_01_01Rule004SinPowerReduction_holds_real_integer_exponents : rubi04_01_01_01Rule004SinPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule004SinPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule004SinPowerReduction, rubi04_01_01_01Rule004SinPowerReductionNondegenerate]) (by simp)
    rubi04_01_01_01Rule004SinPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule005SinClosedForm_holds_complex_integer_exponents : rubi04_01_01_01Rule005SinClosedForm.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_01_01Rule005SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule005SinClosedForm, rubi04_01_01_01Rule005SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_01_01Rule005SinClosedForm_holds_real_integer_exponents : rubi04_01_01_01Rule005SinClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_01_01Rule005SinClosedFormNondegenerate) rfl []
    (by simp [rubi04_01_01_01Rule005SinClosedForm, rubi04_01_01_01Rule005SinClosedFormNondegenerate]) (by simp)
    rubi04_01_01_01Rule005SinClosedFormNondegenerate_holds_real_integer_exponents

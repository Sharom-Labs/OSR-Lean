module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.MonomialDerivatives
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule003SinPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule003SinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule003SinPowerReduction.conditions[1]! ∈ rubi04_01_01_01Rule003SinPowerReduction.conditions by simp [rubi04_01_01_01Rule003SinPowerReduction])
  norm_num [rubi04_01_01_01Rule003SinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

/-- Evaluated Rubi integer test binding parameter n. -/
theorem rubi04_01_01_01Rule004SinPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule004SinPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule004SinPowerReduction.conditions[1]! ∈ rubi04_01_01_01Rule004SinPowerReduction.conditions by simp [rubi04_01_01_01Rule004SinPowerReduction])
  norm_num [rubi04_01_01_01Rule004SinPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

def rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction with
  id := rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "m") (.int 1)), (.gt (.int (-1)) (.var "n")), (.or (.int (.app2 .mul (.int 2) (.var "m"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0))), (.or (.int (.app2 .mul (.int 2) (.var "n"))) (.eq (.app2 .add (.var "m") (.var "n")) (.int 0)))] ++ [(.ne (.var "f") (.int 0))] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bm := gs _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.conditions[0]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,em] at bm
  have hm2 : 1 < m := by exact_mod_cast bm
  have bn := gs _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.conditions[1]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real,en] at bn
  have hn2 : n < -1 := by exact_mod_cast bn
  have hf := gs _ (show .ne (.var "f") (.int 0) ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have q0 : intValue? (env "m"+(-2:ℝ))=some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q1 : intValue? (env "m"+(-1:ℝ))=some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have q2 : intValue? (env "n"+(1:ℝ))=some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have q3 : intValue? (env "n"+(2:ℝ))=some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v:ℝ) (hv : Defined .real (Function.update env "x" v) rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.body) : (env "b"*Real.cos (env "e"+env "f"*v)) ≠ 0 := by
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv
    exact mul_ne_zero (by grind) (by grind)
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul pair
  have nexp : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have av := point v hv
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.integrals[0]! ∈ rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.integrals by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate])
    norm_num [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate,rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn,q0,q1,q2,q3,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e"+env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have up0 := Toolkit.hasDerivAt_zpow_succ (phase.sin.const_mul (env "a")) (m+(-2)) (fun h => False.elim (by omega))
    rw [show m+(-2)+1=m+(-1) by omega] at up0
    have vp := Toolkit.hasDerivAt_zpow_succ (phase.cos.const_mul (env "b")) n (fun _ => pair)
    have ans := (((up0.const_mul (-(env "a"))).mul vp).mul_const ((env "b"*env "f"*(env "n"+1))⁻¹))
    have D := ans.add (slope.const_mul ((env "a")^2*(env "m"+(-1))*((env "b")^2*(env "n"+1))⁻¹))
    convert D using 1
    · funext y
      dsimp [Function.comp]
      ring
    · have m1 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      have m2 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      have n1 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) n (fun _ => pair)
      have n2 := Toolkit.zpow_succ_eq_mul (env "b"*Real.cos (env "e"+env "f"*t)) (n+1) (fun _ => pair)
      rw [show m+(-2)+1=m+(-1) by omega] at m1
      rw [show m+(-1)+1=m by omega] at m2
      rw [show n+1+1=n+2 by omega] at n2
      simp only [m2,m1,n2,n1]
      push_cast
      rw [←em,←en]
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_00_01Rule002SinPowerTimesCosPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_01Rule010CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule007SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule008CosPowerTimesSinPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule009SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_01Rule006CosPowerTimesSinPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.1 #5: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.conditions
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.body
      rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.result rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hl1, hl2, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 := ord.2 _ hl2
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1m.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.cos (e + f * v))
    hb2p.self_of_nhds (hc.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_one _ hb20, K.pow_add_neg_two _ hb10, K.pow_add_two _
    hb20]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.cos (e + f * t)) n = V
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz1 : a * sn = z1 at *
  generalize hz2 : b * cs = z2 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  clear hn1 hg1 hg2 hg3 hb10 hb20 hl1 hl2
  grind

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_complex : rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.x rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.conditions rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.body rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.result
      rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.integrals rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sin A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.mul (.var (m := "a") (by decide) (by
      decide)) (.var (m := "f") (by decide) (by decide))) (mul_ne_zero h0a h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .cos) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hcos, 1, env "a", 1, one_ne_zero, h0a, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * I.sin u) (env "a" * I.sin u) (one_mul _)
    have hy : Function.update env "x" (env "a" * I.sin u) "x" = env "a" * I.sin u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sin (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.sin u := congrArg (fun w => env
      "a" * I.sin w) hφ
    have hq := (TrigPair.sin (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - (env "a" * I.sin u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vcos : evalWithPowers I P (Function.update env "x" v) (.app1 .cos (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.cos hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vcos hn (.of_equalValues (.pow (.expression_to_variable
      (hT.trans hy.symm)) (S.var (by decide)) (by decide)))) (.pow K (.sub_square_div K hy h0a
      ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit
      (-1)) (.lit 1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution .real :=
  rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule003SinPowerTimesCosPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.x rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.conditions rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.body rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.result
      rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.integrals rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.cos A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int (-1)) (.inv K (.mul (.var (m := "a") (by decide) (by
      decide)) (.var (m := "f") (by decide) (by decide))) (mul_ne_zero h0a h0f)))
    refine ⟨_, _, _, _, fr.scaled_trig_function (.var (m := "a") (by decide) (by decide)) h0a _, fun v hF =>
      ?_⟩
    set u := env "e" + env "f" * v
    have hsin : I.sin u ≠ 0 := fr.ne_zero_of_trig_pow_occurs K (o₂ := .sin) (fun _ _ => rfl) "n" (by decide) hF
    refine ⟨trivial, hsin, 1, env "a", 1, one_ne_zero, h0a, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (env "a" * I.cos u) (env "a" * I.cos u) (one_mul _)
    have hy : Function.update env "x" (env "a" * I.cos u) "x" = env "a" * I.cos u :=
      Function.update_self ..
    have hT : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .cos (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = env "a" * I.cos u := congrArg (fun w => env
      "a" * I.cos w) hφ
    have hq := (TrigPair.cos (P := P) A).square u trivial
    rw [← hc'] at hq
    have q1 : 1 - (env "a" * I.cos u / env "a") ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          rw [mul_div_cancel_left₀ _ h0a]
          simp only [zpow_ofNat]
          ring)
      hq
    have vsin : evalWithPowers I P (Function.update env "x" v) (.app1 .sin (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.sin hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K vsin hn (.of_equalValues (.pow (.expression_to_variable
      (hT.trans hy.symm)) (S.var (by decide)) (by decide)))) (.pow K (.sub_square_div K hy h0a
      ⟨trivial, Int.cast_one⟩ q1) (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit
      (-1)) (.lit 1))) (jn) (by ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution .real :=
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_00_01Rule004CosPowerTimesSinPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_complex : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_real : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction_holds_real_integer_exponents : rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_01Rule005SinPowerTimesCosPowerReduction, rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_01Rule005SinPowerTimesCosPowerReductionNondegenerate_holds_real_integer_exponents

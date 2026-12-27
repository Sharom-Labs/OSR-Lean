module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_01.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.Secant
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

def rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate : CalculusRule := { rubi04_05_01_01Rule017PowerOfLinearInCscReduction with
  id := rubi04_05_01_01Rule017PowerOfLinearInCscReduction.id ++ "Nondegenerate"
  conditions := [(.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)), (.gt (.var "n") (.int 2)), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "d") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[0]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.conditions[1]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "d") (.int 0)) ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have hnM3 : intValue? (env "n"+(-3:ℝ)) = some (n+(-3)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have bnd : 2<n := by rw [en] at bound1; exact_mod_cast bound1
  have point (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_05_01_01Rule017PowerOfLinearInCscReduction.body) :
      Real.sin (env "c"+env "d"*v) ≠ 0 ∧ (n<0 → (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*v)) ≠ 0) := by
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at src
    exact src
  have pair := point t source.self_of_nhds
  have nzExp : env "n"+(-1) ≠ 0 := by rw [en]; exact_mod_cast (show n+(-1)≠0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_05_01_01Rule017PowerOfLinearInCscReduction.integrals[0]! ∈ rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.integrals by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction,rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate])
    norm_num [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate,rubi04_05_01_01Rule017PowerOfLinearInCscReduction,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hnM3,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "c" + env "d"*z) (env "d") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c"))
    have co := Toolkit.hasDerivAt_real_cot_comp phase pair.1
    have u := (Toolkit.hasDerivAt_const_mul_csc_comp phase (env "b") pair.1).const_add (env "a")
    have powU := (hasDerivAt_zpow (n+(-2)) (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (Or.inr (by omega))).comp t u
    have explicit := (((co.const_mul (-(env "b")^2)).mul powU).mul_const (((env "d")*((env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have step2 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-3)) (fun h => False.elim (by omega))
      rw [show (n+(-3))+1=(n+(-2)) by omega] at step2
      have step3 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show (n+(-2))+1=(n+(-1)) by omega] at step3
      have step4 := Toolkit.zpow_succ_eq_mul (env "a"+env "b"*RealFunctions.csc (env "c"+env "d"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show (n+(-1))+1=n by omega] at step4
      rw [show (n+(-2))-1=(n+(-3)) by omega]
      simp only [step4,step3,step2]
      rw [←en,Real.cot_eq_cos_div_sin]
      simp only [RealFunctions.csc,one_div]
      have sn := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "c"+env "d"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .csc (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "x") (.pow (.var "a") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.var "a") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "b") (.int (-1)))) (.app1 .sin (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x")))))) (.int (-1)))))]
  independent := ["a", "b", "c", "d"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)]
  priority := 13529
  description := "RUBI 4.5.1.1 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n:17" "4 Trig functions/4.5 Secant/4.5.1.1 (a+b sec)^n.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.conditions rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.result rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ha : env "a" ≠ 0 := by
    have h := hc (.ne (.var "a") (.int 0)) (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hb : env "b" ≠ 0 := by
    have h := hc (.ne (.var "b") (.int 0)) (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate])
    simpa [Condition.Holds, Defined, eval] using h
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body →
      Real.sin (env "c" + env "d" * w) ≠ 0 ∧
        1 + env "a" * (env "b")⁻¹ * Real.sin (env "c" + env "d" * w) ≠ 0 := by
    intro w h
    simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc] at h
    obtain ⟨hsw, hne⟩ := h
    refine ⟨hsw, ?_⟩
    intro h0
    apply hne
    field_simp
    field_simp at h0
    linear_combination h0
  obtain ⟨hs0, hq0⟩ := hD t hF.self_of_nhds
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    simpa [Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, hb] using (hD w hw).2
  · filter_upwards with w
    simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one, ha]
  · simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1")
        ((1 + env "a" * (env "b")⁻¹ * Real.sin (env "c" + env "d" * t))⁻¹) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.result) =
        fun w => w * (env "a")⁻¹ + -(env "a")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, Toolkit.intValue_real_neg_one]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate.body =
        (env "a" + env "b" * (Real.sin (env "c" + env "d" * t))⁻¹)⁻¹ := by
      simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate, eval, FieldInterpretation.real, Toolkit.intValue_real_neg_one, RealFunctions.csc]
    rw [hfun, hEF]
    refine (((hasDerivAt_id t).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    generalize Real.sin (env "c" + env "d" * t) = S at hs0 hq0 ⊢
    have hq1 : env "b" + env "a" * S ≠ 0 := by
      intro h0; apply hq0; field_simp; linear_combination h0
    rw [show 1 + env "a" * (env "b")⁻¹ * S = (env "b" + env "a" * S) / env "b" by
      field_simp]
    rw [show env "a" + env "b" * S⁻¹ = (env "b" + env "a" * S) / S by field_simp; ring]
    generalize hE : env "b" + env "a" * S = D at hq1 ⊢
    field_simp
    rw [← hE]
    ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_05_01_01Rule010PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule012PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction
  _root_.OSR.Rubi.rubi04_05_01_01Rule020PowerOfLinearInCscReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.5.1.1 #17: lowering `n` by 3. -/
theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (cotd : ∀ z, I.fnDefined .csc z → I.fnDefined .cot z)
    (cscr : ∀ z, I.fnDefined .csc z → I.fn .csc z ^ 2 = 1 + I.fn .cot z ^ 2)
    (cscd : ∀ a b t, I.fnDefined .csc (a + b * t) →
      HasDerivAt (fun v => I.fn .csc (a + b * v))
        (-(I.fn .csc (a + b * t) * I.fn .cot (a + b * t)) * b) t ∧
      HasDerivAt (fun v => I.fn .cot (a + b * v)) (-(I.fn .csc (a + b * t) ^ 2) * b) t)
    (ord2 : (∀ a, I.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, I.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, I.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, I.lt 1 a → I.lt 0 b → ¬a + b + -1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.conditions
      rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.body
      rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.result rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have hx : ¬n + -1 = 0 := (ord2.2.1 _ hcs.2.1).1
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn1, -, -, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hbk := hb1.mono fun x h => cotd _ h
  have hb2k := hb2.mono fun x h => Toolkit.pow_defined_add_neg_three K h
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  obtain ⟨hcs', hco⟩ := cscd c d t hb1.self_of_nhds
  refine (((((hco.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.csc
    (c + d * v)) hb2n.self_of_nhds (((hcs').const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, Toolkit.pow_add_neg_three K _ hb20]
  generalize P.pow (a + b * I.fn UnaryOperation.csc (c + d * t)) n = V
  have hsc := cscr (c + d * t) hb1.self_of_nhds
  generalize I.fn .csc (c + d * t) = cn at *
  generalize I.fn .cot (c + d * t) = kn at *
  generalize hz2 : a + b * cn = z2 at *
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn1 hn2 hg1 hb20
  grind

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_cot_defined_of_csc_defined Toolkit.real_csc_sq_eq_one_add_cot_sq Toolkit.hasDerivAt_real_csc_linear_and_cot_linear
    Toolkit.real_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_cot_defined_of_csc_defined Toolkit.complex_csc_sq_eq_one_add_cot_sq
    Toolkit.hasDerivAt_complex_csc_linear_and_cot_linear Toolkit.complex_linear_exponents_ne_zero_of_order

theorem rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_complex : rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

end

/-! Integrands that are monomials in two functions of the argument. -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.conditions rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.body
        rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.result rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.integrals := by
  refine L.reduction_holds (derivative% rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers,
      evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  obtain ⟨H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hn1 : 1 + a * b⁻¹ * I.sin (c + d * x) ≠ 0 := by
    rw [show 1 + a * b⁻¹ * I.sin (c + d * x) = ((a * I.sin (c + d * x) + b)) / (b) by
        (generalize I.sin (c + d * x) = X2 at *; field_simp <;> ring)]
    exact div_ne_zero ((fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a) (b := b) (u := c + d * x)
        (L.fn.csc_ne _ H5) H6) (by linear_combination h))) (H3)
  refine ⟨⟨H3, hn1⟩, ⟨H2, H2⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((b * I.fn .csc (c + d * x)) / ((a + b * I.fn .csc (c + d * x)) *
      (a * I.sin (c + d * x) + b))) (L.fn.sin_csc (c + d * x)) ?_
  have hx1 : I.fn .csc (c + d * x) ≠ 0 := (L.fn.csc_ne_zero H5)
  have hn2 : a * I.sin (c + d * x) + b ≠ 0 := fun h => (fun h => (L.fn.add_mul_sin_ne_zero_of_csc (a := a)
      (b := b) (u := c + d * x) (L.fn.csc_ne _ H5) H6) (by linear_combination h))
    (show a * I.sin (c + d * x) + b = 0 by linear_combination h)
  generalize I.fn .csc (c + d * x) = X1 at *
  generalize I.sin (c + d * x) = X2 at *
  generalize eD1 : 1 + a * b⁻¹ * X2 = D1 at *
  generalize eD2 : a + b * X1 = D2 at *
  generalize eD3 : a * X2 + b = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_real : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.HoldsForAllExponents .real :=
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.real

theorem rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_complex : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_complex : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_real : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi04_05_01_01Rule017PowerOfLinearInCscReduction_holds_real_integer_exponents : rubi04_05_01_01Rule017PowerOfLinearInCscReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule017PowerOfLinearInCscReduction, rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate]) (by simp)
    rubi04_05_01_01Rule017PowerOfLinearInCscReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy_holds_real_integer_exponents : rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate) rfl []
    (by simp [rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopy, rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate]) (by simp)
    rubi04_05_01_01Rule018OneOverLinearInCscReductionListCopyNondegenerate_holds_real_integer_exponents

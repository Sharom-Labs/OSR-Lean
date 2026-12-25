module

public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Rubi.Chapter04.Section04_01_01_01.StatedRules001To036
public import OSR.Toolkit.MonomialPower
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter04.Section04.Lemmas
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.FactorReduction
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.MonomialCarry
import OSR.Toolkit.Syntax
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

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
       all_goals first | (apply _root_.OSR.Rubi.Section04_01_06.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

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
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "m")) (.pow (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.int (-1)) (.pow (.var "x") (.int 2)))) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1))))) (.pow (.pow (.var "x") (.var "n")) (.int (-1)))))]
  substs := [("I1", (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))]
  independent := ["e", "f", "m", "n"]
  conditions := [.int (.var "m"),
    .int (.var "n"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .ne (.var "f") (.int 0)]
  priority := 19041
  description := "RUBI 4.1.0.2 #2"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:2" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#2"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents {K : Type} [NontriviallyNormedField K] [CharZero K] (I : FieldInterpretation K)
    (dt : ∀ z, HasDerivAt I.cos (-I.sin z) z)
    (dtan : ∀ z, I.tanDefined z ↔ I.cos z≠0) (eqtan : ∀ z,I.tan z=I.sin z/I.cos z)
    (pyth : ∀ z, I.sin z^2+I.cos z^2=1) :
    SubstitutionHolds I "x" rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.body rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.result rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.integrals rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.body (rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:K) = some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  have i2 : I.toInt? (2:K) = some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions[0]! ∈ rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate])
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g0
  have g1 := hc _ (show rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions[1]! ∈ rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate])
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g1
  have g2 := hc _ (show rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate])
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g2
  have g3 := hc _ (show rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions[3]! ∈ rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.conditions by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate])
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Condition.Holds, Defined, eval, im, i2] at g3
  obtain ⟨m,hm⟩ := g0
  obtain ⟨n,hn⟩ := g1
  obtain ⟨j,hj⟩ := g2
  have em := (I.toInt?_eq _ _).mp hm
  have en := (I.toInt?_eq _ _).mp hn
  have ej := (I.toInt?_eq _ _).mp hj
  have parity : m+n=2*j+1 := by
    exact_mod_cast (show (m:K)+n=2*(j:K)+1 by rw [←em,←en,←ej]; ring)
  have ht := hF.self_of_nhds
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate, Defined, eval, im, i2, hm,hn,dtan] at ht
  let z := env "e"+env "f"*t
  let S := I.sin z
  let C := I.cos z
  have hC : C≠0 := by tauto
  have dS : m<0 → S≠0 := by tauto
  have dT : n<0 → S/C≠0 := by rw [←eqtan]; tauto
  obtain ⟨dj,powers⟩ := zpow_mul_div_zpow_eq_of_odd_sum dS dT parity
  have eqs : 1+ -C^2=S^2 := by linear_combination -(pyth z)
  have nj : j<0 → ∀ᶠ u in 𝓝 C, 1+ -u^2 ≠ 0 := fun h =>
    (continuousAt_const.add (continuousAt_id.pow 2).neg).eventually_ne
      (show 1+ -C^2≠0 by rw [eqs]; exact pow_ne_zero _ (dj h))
  have nc : ∀ᶠ u in 𝓝 C, u≠0 := continuousAt_id.eventually_ne hC
  have dz := ((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e")
  have du := (dt z).comp t dz
  rnorm [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,i2,hn,hm,hj]
  refine ⟨g3, ⟨nj, fun _ => nc, nc.mono fun _ hz => zpow_ne_zero n hz⟩, _, du, ?_⟩
  rw [eqtan]
  change S^m*(S/C)^n = -((env "f")⁻¹*((1+ -C^2)^j*(C^n)⁻¹)*(-S*(env "f"*1)))
  rw [eqs,powers]
  field_simp [g3]

theorem rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.Holds .real :=
  rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real Real.hasDerivAt_cos (fun _ => Iff.rfl)
    Real.tan_eq_sin_div_cos Real.sin_sq_add_cos_sq

theorem rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate.Holds .complex :=
  rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex Complex.hasDerivAt_cos (fun _ => Iff.rfl)
    Complex.tan_eq_sin_div_cos Complex.sin_sq_add_cos_sq

end

section
open OSR OSR.Calculus

def rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "m")), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0))) ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : m < -1 := by rw [em] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*Real.sin (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have Breg (v:ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.body)
      (neg : n-1<0) : (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0 := by
    have H := point v src
    have hsin := right_ne_zero_of_mul (H.2.1 (by omega))
    have htan : Real.tan (env "e"+env "f"*v) ≠ 0 := by rw [Real.tan_eq_sin_div_cos]; exact div_ne_zero hsin H.1
    by_cases nn : n=0
    · exact mul_ne_zero (hscale.resolve_right (by rw [en,nn]; simp)) htan
    · exact H.2.2 (by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    have bn := Breg v hv
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction,rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have sn := right_ne_zero_of_mul (pair.2.1 (by omega))
    have u : HasDerivAt (fun v => env "a"*Real.sin (env "e"+env "f"*v))
        ((env "a"*Real.sin (env "e"+env "f"*t))*(env "f"*Real.cos (env "e"+env "f"*t)/Real.sin (env "e"+env "f"*t))) t := by
      apply (phase.sin.const_mul _).congr_deriv
      field_simp
    have v : HasDerivAt (fun y => env "b"*Real.tan (env "e"+env "f"*y))
        ((env "b"*Real.tan (env "e"+env "f"*t))*(env "f"/(Real.sin (env "e"+env "f"*t)*Real.cos (env "e"+env "f"*t)))) t := by
      apply (((Real.hasDerivAt_tan pair.1).comp t phase).const_mul _).congr_deriv
      rw [Real.tan_eq_sin_div_cos]
      field_simp [pair.1,sn]
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+2) (fun _ => pair.2.1 (by omega))
    have vp := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative v (n+(-1)) (Breg t source.self_of_nhds)
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "a")^2*(env "f")*((env "m")+(env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+2)*((env "a")^2*((env "m")+(env "n")+1))⁻¹))
    convert ans using 1
    · push_cast
      have stepm5 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := Toolkit.zpow_succ_eq_mul (env "a"*Real.sin (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => (Breg t source.self_of_nhds h))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u m (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := ((up.mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-(((env "m")+(env "n")+1)*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
open OSR OSR.Calculus

def rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.int (-1)) (.var "n")), (.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.gt (.var "n") (.int 1)), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "f") (.int 0)] }

def rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1)))), (.or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1)))))), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

def rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate : CalculusRule := { rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction with
  id := rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.id ++ "Nondegenerate"
  conditions := [(.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1))), (.or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1)))))), (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)), (.int (.app2 .mul (.int 2) (.var "m"))), (.int (.app2 .mul (.int 2) (.var "n")))] ++ [.ne (.var "b") (.int 0), .ne (.var "f") (.int 0)] }

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : n < -1 := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : 1 < m := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n = -3 := by
        exact_mod_cast (show 2*(n:ℝ) = -3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have hb := left_ne_zero_of_mul (pair.2.2 (by omega))
  have hn1 : env "n"+1 ≠ 0 := by rw [en]; exact_mod_cast (show n+1 ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "n")+1))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "a")^2*((env "m")+(-2))*((env "b")^2*((env "n")+1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      have stepn6 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(1)) (fun h => pair.2.2 (by omega))
      rw [show n+(1)+1=n+(2) by omega] at stepn6
      simp only [stepn6,stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have bnd1 : m < -1 := by
    rcases bound2 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=3 := by
        exact_mod_cast (show 2*(n:ℝ)=3 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u m (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "a")^2*(env "m"))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm5 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn3 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : 1 < n := by rw [en] at bound0; exact_mod_cast bound0
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u m (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v (n+(-2)) (fun h => False.elim (by omega))
    rw [show n + (-2) + 1 = n + (-1) by omega] at vp0
    have vp := vp0
    have explicit := (((up.const_mul ((env "b"))).mul vp).mul_const (((env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul (-((env "b")^2*((env "n")+(-1))*((env "m")+(env "n")+(-1))⁻¹)))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      push_cast
      have stepn3 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-2)) (fun h => False.elim (by omega))
      rw [show n+(-2)+1=n+(-1) by omega] at stepn3
      have stepn4 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n+(-1)) (fun h => False.elim (by omega))
      rw [show n+(-1)+1=n by omega] at stepn4
      simp only [stepn4,stepn3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : m < -1 := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n= -1 := by
        exact_mod_cast (show 2*(n:ℝ)= -1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  have ha := left_ne_zero_of_mul (pair.2.1 (by omega))
  have hm0 : env "m" ≠ 0 := by rw [em]; exact_mod_cast (show m ≠ 0 by omega)
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u m (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((-1:ℝ))).mul vp).mul_const (((env "b")*(env "f")*(env "m"))⁻¹))
    have ans := explicit.add (slope.const_mul (((env "m")+(env "n")+1)*((env "a")^2*(env "m"))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
      ring
    · simp only [Function.comp_apply] at *
      have stepm5 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m) (fun h => pair.2.1 (by omega))
      have stepm6 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(1)) (fun h => pair.2.1 (by omega))
      rw [show m+(1)+1=m+(2) by omega] at stepm6
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm6,stepm5]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.Holds .real := by
  intro env gs t source
  rcases hm : intValue? (env "m") with _ | m
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm] at hs
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _ | n
  · have hs := source.self_of_nhds
    simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn] at hs
  have en := (intValue?_eq_some_iff _ _).1 hn
  have bound0 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[0]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound0
  have bound1 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound1
  have bound2 := gs _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,Condition.Holds,Defined,eval,FieldInterpretation.real] at bound2
  have hscale := gs _ (show (.ne (.var "b") (.int 0)) ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hscale
  have hf := gs _ (show (.ne (.var "f") (.int 0)) ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
  norm_num [Condition.Holds,Defined,eval,FieldInterpretation.real] at hf
  have bnd0 : 1 < m := by
    rcases bound1 with ok | no
    · rw [em] at ok; exact_mod_cast ok
    · rw [en] at no
      have impossible : 2*n=1 := by
        exact_mod_cast (show 2*(n:ℝ)=1 by linarith)
      omega
  have hmM2 : intValue? (env "m"+(-2:ℝ)) = some (m+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmM1 : intValue? (env "m"+(-1:ℝ)) = some (m+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP1 : intValue? (env "m"+(1:ℝ)) = some (m+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hmP2 : intValue? (env "m"+(2:ℝ)) = some (m+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hnM2 : intValue? (env "n"+(-2:ℝ)) = some (n+(-2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnM1 : intValue? (env "n"+(-1:ℝ)) = some (n+(-1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP1 : intValue? (env "n"+(1:ℝ)) = some (n+(1)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have hnP2 : intValue? (env "n"+(2:ℝ)) = some (n+(2)) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have point (v : ℝ) (src : Defined FieldInterpretation.real (Function.update env "x" v) rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.body) :
      Real.cos (env "e"+env "f"*v) ≠ 0 ∧ (m<0 → (env "a"*RealFunctions.sec (env "e"+env "f"*v)) ≠ 0) ∧ (n<0 → (env "b"*Real.tan (env "e"+env "f"*v)) ≠ 0) := by
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hm,hn] at src
    refine ⟨by tauto,fun h => mul_ne_zero ?_ ?_,fun h => mul_ne_zero ?_ ?_⟩ <;> tauto
  have pair := point t source.self_of_nhds
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · filter_upwards [source] with v hv
    have nz := point v hv
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2] at hv ⊢
    grind
  · have slope := slopes _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.integrals[0]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.integrals by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate])
    norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction,rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate,Defined,eval,FieldInterpretation.real,assignmentWithIntegralValues,hn,hm,hmM2,hmM1,hmP1,hmP2,hnM2,hnM1,hnP1,hnP2,-mul_inv_rev] at slope ⊢
    have phase : HasDerivAt (fun z:ℝ => env "e" + env "f"*z) (env "f") t := by
      simpa using (((hasDerivAt_id' t).const_mul (env "f")).const_add (env "e"))
    have u := Toolkit.hasDerivAt_const_mul_sec_comp phase (env "a") pair.1
    have v := ((Real.hasDerivAt_tan pair.1).comp t phase).const_mul (env "b")
    have up := Toolkit.hasDerivAt_zpow_of_logarithmic_derivative u (m+(-2)) (fun h => pair.2.1 (by omega))
    have vp0 := Toolkit.hasDerivAt_zpow_succ v n (fun h => pair.2.2 h)
    have vp := vp0
    have explicit := (((up.const_mul ((env "a")^2)).mul vp).mul_const (((env "b")*(env "f")*((env "m")+(env "n")+(-1)))⁻¹))
    have ans := explicit.add (slope.const_mul ((env "a")^2*((env "m")+(-2))*((env "m")+(env "n")+(-1))⁻¹))
    convert ans using 1
    · funext y
      dsimp [Function.comp]
    · simp only [Function.comp_apply] at *
      push_cast
      have stepm3 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-2)) (fun h => False.elim (by omega))
      rw [show m+(-2)+1=m+(-1) by omega] at stepm3
      have stepm4 := Toolkit.zpow_succ_eq_mul (env "a"*RealFunctions.sec (env "e"+env "f"*t)) (m+(-1)) (fun h => False.elim (by omega))
      rw [show m+(-1)+1=m by omega] at stepm4
      have stepn5 := Toolkit.zpow_succ_eq_mul (env "b"*Real.tan (env "e"+env "f"*t)) (n) (fun h => pair.2.2 (by omega))
      simp only [stepn5,stepm4,stepm3]
      rw [←em,←en]
      rw [Real.tan_eq_sin_div_cos]
      simp only [RealFunctions.sec,one_div]
      have co := pair.1
      have circle := Real.sin_sq_add_cos_sq (env "e"+env "f"*t)
      field_simp
      ring_nf at *
      grind

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_zero _root_.OSR.Toolkit.intValue_real_three _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_six _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_six _root_.OSR.Toolkit.intValue_real_neg_four _root_.OSR.Toolkit.intValue_real_neg_three _root_.OSR.Toolkit.intValue_real_neg_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four
open OSR OSR.Calculus Filter Topology
set_option linter.unusedSimpArgs false

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions[4]! ∈ rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions[1]! ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions[4]! ∈ rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions[2]! ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_conditions_imply_m_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "m" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[3]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions[4]! ∈ rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.conditions by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction])
  norm_num [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReduction_conditions_imply_n_is_half_integer (env : String → ℝ) (guards : ∀ g ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions, g.Holds .real env) :
    ∃ k : ℤ, env "n" = (k:ℝ)/2 := by
  have g := guards _ (show rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions[2]! ∈ rubi04_01_01_01Rule034PowerOfLinearInSinReduction.conditions by simp [rubi04_01_01_01Rule034PowerOfLinearInSinReduction])
  norm_num [rubi04_01_01_01Rule034PowerOfLinearInSinReduction, Condition.Holds, Defined, eval, FieldInterpretation.real] at g
  obtain ⟨k,hk⟩ := g
  have eq := (intValue?_eq_some_iff _ _).1 hk
  exact ⟨k,by linarith⟩

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm with non-degeneracy conditions (numerically checked) -/
def rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate : CalculusRule where
  id := "integration.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15"
  shape := .antideriv; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m")) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .mul (.var "a") (.app1 .sec (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "m"))) (.pow (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int (-1))))
  independent := ["a", "b", "e", "f", "m", "n"]
  conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0)]
  priority := 13741
  description := "RUBI 4.1.0.2 #15"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n:15" "4 Trig functions/4.1 Sine/4.1.0.2 (a trg)^m (b tan)^n.m#15"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

set_option maxHeartbeats 1750000 in
theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real_integer_exponents : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.Holds .real := by
  apply antiderivative_holds_of_symbolic_derivative_on_open DerivativeLaws.real rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.body rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.result
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hm] at h
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have idx0 : intValue? ((((n:ℝ) + 1) + -1) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx1 : intValue? (((m:ℝ) + -1) : ℝ) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx2 : intValue? (((n:ℝ) + 1) : ℝ) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx3 : intValue? ((-1 + -1) : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx4 : intValue? ((m:ℝ) : ℝ) = some (m) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx5 : intValue? ((n:ℝ) : ℝ) = some (n) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx6 : intValue? (-1 : ℝ) = some (-1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx7 : intValue? (-2 : ℝ) = some (-2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx8 : intValue? (0 : ℝ) = some (0) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx9 : intValue? (1 : ℝ) = some (1) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx10 : intValue? (2 : ℝ) = some (2) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  have idx11 : intValue? (3 : ℝ) = some (3) :=
    (intValue?_eq_some_iff _ _).mpr (by nextCast)
  nextNorm at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  nextSub at idx0 idx1 idx2 idx3 idx4 idx5 idx6 idx7 idx8 idx9 idx10 idx11
  have guard0 := hcs (rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions[0]!) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate])
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard0
  have guard1 := hcs (rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions[1]!) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate])
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at guard1
  have intGuard0 : (m + n + 1 : ℤ) = 0 := by exact_mod_cast guard0
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Defined, eval, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11] at h0
  repeat' casesm* _ ∧ _
  refine ⟨?_, ?_, ?_⟩
  all_goals norm_num [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, Defined, eval, IsDifferentiable, derivativeExpr, Expr.varList, DerivativeLaws.real, FieldInterpretation.real, em, en, idx0, idx1, idx2, idx3, idx4, idx5, idx6, idx7, idx8, idx9, idx10, idx11]
  all_goals try solve | grind -ring (splits := 5)
  have dom0 : (env "a" * (RealFunctions.sec (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ (m + (-1)) := by nextDom
  have power0_1 : (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^m = (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) * (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^exponent)
      (show m = (m + (-1))+(1:ℕ) by omega)).trans (zpow_add_int (env "a" * (RealFunctions.sec (env "e" + (env "f" * t)))) (m + (-1)) 1 dom0)
  try simp only [power0_1]
  generalize (env "a" * (RealFunctions.sec (env "e" + (env "f" * t))))^(m + (-1)) = W0
  have dom1 : (env "b" * (Real.tan (env "e" + (env "f" * t)))) ≠ 0 ∨ 0 ≤ n := by nextDom
  have power1_1 : (env "b" * (Real.tan (env "e" + (env "f" * t))))^(n + (1)) = (env "b" * (Real.tan (env "e" + (env "f" * t))))^n * (env "b" * (Real.tan (env "e" + (env "f" * t))))^1 := by
    exact (congrArg (fun exponent : ℤ => (env "b" * (Real.tan (env "e" + (env "f" * t))))^exponent)
      (show (n + (1)) = n+(1:ℕ) by omega)).trans (zpow_add_int (env "b" * (Real.tan (env "e" + (env "f" * t)))) n 1 dom1)
  try simp only [power1_1]
  generalize (env "b" * (Real.tan (env "e" + (env "f" * t))))^n = W1
  nextTrig at *
  have circle := Real.sin_sq_add_cos_sq (env "e" + (env "f" * t))
  generalize Real.sin (env "e" + (env "f" * t)) = S at *
  generalize Real.cos (env "e" + (env "f" * t)) = C at *
  field_simp [*]
  grobner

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
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.1.0.2 #14: the prefactor `(a cot)ᵐ (b tan)ᵐ` is locally constant. -/
theorem rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting_holds_real : rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  have A := PowerAlgebraLaws.real
  have fc := TrigAndExpLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.conditions
    rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.result
      rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_02Rule016CotPowerTimesTanPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hF
  obtain ⟨hm, hn⟩ := hcs
  have h5 : ∀ᶠ x in 𝓝 t, ∀ p, PowerExtension.real.powDefined (b * FieldInterpretation.real.tan (e + f * x)) p := by
    filter_upwards [h4] with x h p
    refine Or.inl (h.resolve_right ?_)
    rintro ⟨-, k, hk⟩
    exact hn k ((FieldInterpretation.real.toInt?_eq _ _).2 hk)
  refine ⟨⟨h3, h5.mono fun x h => h _⟩, fun Φ h => ⟨⟨⟨h1, h2⟩, h3, h5.mono fun x h => h _⟩, ?_⟩⟩
  have e1 : ∀ v, FieldInterpretation.real.fn .cot v = (FieldInterpretation.real.tan v)⁻¹ := fun v => by
    rw [fc.tan_eq, fc.cot_eq, mul_inv, inv_inv, mul_comm]
  simp only [e1] at *
  have c0 := fc.tan_ne _ h3.self_of_nhds
  have ht : HasDerivAt (fun v => FieldInterpretation.real.tan (e + f * v))
      ((FieldInterpretation.real.cos (e + f * t) ^ 2)⁻¹ * f) t := by
    simp only [fc.tan_eq]
    refine ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _)
      (((hasDerivAt_id' t).const_mul f).const_add e)).fun_mul
      ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.cos _) (((hasDerivAt_id' t).const_mul f).const_add
      e)).fun_inv c0)).congr_deriv ?_
    have hs := fc.sq (e + f * t)
    field_simp
    linear_combination f * hs
  have hp := Section04.hasDerivAt_real_pow_mul_pow_inv_zero (g := b) (h := a) ht (h5.self_of_nhds m) h2.self_of_nhds
  simp only [mul_comm (PowerExtension.real.pow (b * _) m)] at hp
  refine Section04.hasDerivAt_mul_of_hasDerivAt_zero hp h ?_
  have hq := (A.add _ _ _ (h5.self_of_nhds m) (h5.self_of_nhds (n + -m))).2
  rw [show m + (n + -m) = n by ring] at hq
  rw [hq]
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 4.1.0.2 #10: `(a sin)^m tan^n = (a sin)^(m+n) / (a^n cos^n)` for an integer `n`, where `m` is
not an integer. -/
theorem rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting_holds_real : rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.conditions
    rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.body rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.result
      rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting.integrals
  intro env hcs t hF
  simp [rubi04_01_00_02Rule012SinPowerTimesTanPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Section04_01.real_sin_eq, Section04_01.real_cos_eq, Section04_01.real_tan_eq, Section04_01.real_tanDefined_iff] at *
  obtain ⟨⟨j, hj⟩, hni⟩ := hcs
  rw [FieldInterpretation.real.toInt?_eq] at hj
  subst hj
  obtain ⟨hS, hC, hT⟩ := hF
  have hS : ∀ᶠ x in 𝓝 t, 0 < a * Real.sin (e + f * x) :=
    hS.mono fun x h => h.resolve_right fun ⟨_, k, hk⟩ => hni k ((FieldInterpretation.real.toInt?_eq _ _).2 hk)
  have ha : a ≠ 0 := fun h => by have := hS.self_of_nhds; rw [h, zero_mul] at this; exact this.false
  refine ⟨⟨hS.mono fun x h => Or.inl h, hC.mono fun x h => Or.inr ⟨h, j, rfl⟩,
    hC.mono fun x h => Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ h)⟩,
    fun Φ i1 => ⟨⟨Or.inr ⟨ha, j, rfl⟩, Or.inl (by rw [Real.rpow_intCast]; exact zpow_ne_zero _ ha)⟩,
      (i1.const_mul _).congr_deriv ?_⟩⟩
  have hs := hS.self_of_nhds
  have hc := hC.self_of_nhds
  have hsn : Real.sin (e + f * t) ≠ 0 := right_ne_zero_of_mul hs.ne'
  rw [Real.rpow_add hs, Real.tan_eq_sin_div_cos]
  simp only [Real.rpow_intCast]
  rw [mul_zpow, div_zpow]
  generalize (a * Real.sin (e + f * t)) ^ m = U
  have := zpow_ne_zero j ha
  have := zpow_ne_zero j hc
  have := zpow_ne_zero j hsn
  field_simp

end

section
open OSR OSR.Calculus

/-- `rubi4102r7` with the condition `f ≠ 0`. -/
def rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction with
    id := rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .or (.ne (.var "n") (.app2 .mul (.int (-3)) (.pow (.int 2) (.int (-1))))) (.ne (.var "m") (.int 1))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #7: raising `n` by 2. -/
theorem rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.body
        rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.result
      rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate, rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hd2.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4102r3` with the condition `f ≠ 0`. -/
def rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction with
    id := rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "n") (.int 1),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "m") (.int (-1))),
    .or (.gt (.int (-1)) (.var "m")) (.eq (.var "n") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #3: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.body
        rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.result
      rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate, rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, -, -, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬n + -1 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hd1.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.tan (e + f * v)) hd3.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + (-2)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp3 : P.pow (a * I.sin (e + f * t)) (m + 2) = P.pow (a * I.sin (e + f * t)) m *
    (a * I.sin (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + 2) = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `rubi4102r8` with the conditions `f ≠ 0` and `m ≠ 0`. -/
def rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction with
    id := rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.or (.gt (.var "m") (.int 1)) (.eq (.var "m") (.int 1)),
    .or (.gt (.var "m") (.int 1)) (.eq (.var "n") (.app2 .mul (.int 1) (.pow (.int 2) (.int (-1))))),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0), .ne (.var
      "m") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #8: lowering `m` by 2. -/
theorem rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.body
        rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.result
      rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate, rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨-, -, hi1, hi2, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_neg).fun_add (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W2 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #4: lowering `n` by 2. -/
theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.conditions
      rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.body
        rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.result
      rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hk1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-2)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬n + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).const_mul _).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * I.tan (e + f * v)) hd2.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _))).mul_const _).fun_add ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * I.tan (e + f * t)) (n + (-1)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + (-2)) = P.pow (b * I.tan (e + f * t)) n /
    (b * I.tan (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 hp1 hp2
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-1)) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + (-2)) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W4 at *
  have hsc4 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1
  grind

theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction.HoldsForAllExponents
  .complex :=
  rubi04_01_00_02Rule006SinPowerTimesTanPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi4102r6` with the condition `f ≠ 0`. -/
def rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate : CalculusRule :=
  { rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction with
    id := rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "n"),
    .gt (.var "m") (.int 1),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n"))] ++ [.ne (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #6: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.body
        rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.result
      rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate, rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hl1, hl2, hi1, hi2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := fc.tan_ne _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a * I.sin (e + f * x)) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 2) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * I.tan (e + f * x)) (n + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬m = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hba.self_of_nhds
    ((hasDerivAt_fun_comp (f := fun v => e + f * v) (fc.sin _) (((hasDerivAt_id' t).const_mul _).const_add
    _)).const_mul _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hd3.self_of_nhds ((hasDerivAt_fun_comp (f := fun v => e + f * v) (Toolkit.hasDerivAt_fieldInterpretation_tan fc hbb0)
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a * I.sin (e + f * t)) (m + (-2)) = P.pow (a * I.sin (e + f * t)) m /
    (a * I.sin (e + f * t)) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (b * I.tan (e + f * t)) (n + 1) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (b * I.tan (e + f * t)) (n + 2) = P.pow (b * I.tan (e + f * t)) n *
    (b * I.tan (e + f * t)) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  simp only [fc.tan_eq] at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 1) = W1 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) (n + 2) = W2 at *
  generalize P.pow (b * (I.sin (e + f * t) * (I.cos (e + f * t))⁻¹)) n = W3 at *
  generalize P.pow (a * I.sin (e + f * t)) (m + (-2)) = W4 at *
  generalize P.pow (a * I.sin (e + f * t)) m = W5 at *
  have hsc5 := fc.sq (e + f * t)
  generalize I.sin (e + f * t) = sn1 at *
  generalize I.cos (e + f * t) = cs1 at *
  have hba_a : a ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hba0
  have hbc_b : b ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_sn1 : sn1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  have hbc_cs1 : cs1 ≠ 0 := by
    rintro rfl
    simp at hbc0
  field_simp
  grind

theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex :=
  rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp]
  _root_.OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm
  _root_.OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction
  _root_.OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 4.1.0.2 #11: raising `m` by 2. -/
theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2, hb3⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb30 := K.ne_zero _ _ hb3.self_of_nhds
  have hb1q := hb1.mono fun x h => K.defined_add_two h
  have hb3m := hb3.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬a ^ 2 = 0 := by grind
  have hg2 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb30 (by simp [tri.1, h])
  have hb1c := left_ne_zero_of_mul hb10
  have hb3c := left_ne_zero_of_mul hb30
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.sin (e + f * v)) hb1q.self_of_nhds
    (hs.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb3m.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_two _ hb10, K.pow_add_neg_one _ hb30]
  generalize P.pow (a * I.sin (e + f * t)) m = U
  generalize P.pow (b * I.tan (e + f * t)) n = W
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  generalize hw1 : m + n + 1 = w1 at *
  field_simp
  subst hw1
  clear hn1 hn2 hn3 hg1 hg2 hb10 hb30 hb1c hb3c hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #15: closed form. -/
theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.conditions
      rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.body
      rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨he1, ⟨hn1, hn2⟩, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, ?_⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have hb2c := left_ne_zero_of_mul hb20
  have hb4c := left_ne_zero_of_mul hb40
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  clear trig
  field_simp
  clear hn1 hn2 hn3 hb20 hb40 hb2c hb4c tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients

theorem rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_complex : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives
    Toolkit.complex_trig_quotients

/-- 4.1.0.2 #20: lowering `m` by 2 and raising `n` by 2. -/
theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #21: raising `n` by 2. -/
theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4q := hb4.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬b = 0 := by grind
  have hg2 : ¬n + 1 = 0 := by grind
  have hg3 : ¬b ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine ((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : n + 1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #22: raising `m` by 2 and lowering `n` by 2. -/
theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hl2, -, -, -, hn1⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hl2 : ¬m = 0 := by
    rcases hl2 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_two _ hb20, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hg1 hg2 hg3 hb20 hb40 hl1 hl2 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #23: lowering `n` by 2. -/
theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, hn1, -, -, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb4n := hb4.mono fun x h => K.defined_add_neg_two h
  have hb4m := hb4.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4m.self_of_nhds (ht.const_mul _))).mul_const _).add ((h1.const_mul _).neg)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb40, K.pow_add_neg_two _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #24: raising `m` by 2. -/
theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, -, -, hn1, hn2⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.2 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2q := hb2.mono fun x h => K.defined_add_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  have hg1 : ¬m = 0 := by grind
  have hg2 : ¬a ^ 2 = 0 := by grind
  have hg3 : ¬a = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2.self_of_nhds
    (hse.const_mul _)).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb40, K.pow_add_two _ hb20]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  field_simp
  subst hz2 hz4
  clear hn1 hn2 hg1 hg2 hg3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 4.1.0.2 #25: lowering `m` by 2. -/
theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (tri : (∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) ∧ (∀ z, I.fn .sec z = (I.cos z)⁻¹) ∧
      (∀ z, I.fn .csc z = (I.sin z)⁻¹) ∧ (∀ z, I.cos z ≠ 0 → I.fnDefined .sec z) ∧
      ∀ z, I.tanDefined z → I.cos z ≠ 0)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.conditions
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.body
      rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.result rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hb1, hb2⟩, hb3, hb4⟩ := hF
  obtain ⟨hl1, -, hn1, -, -, hn2, hn3⟩ := hcs
  have hl1 : ¬m = 0 := by
    rcases hl1 with h | h
    · exact (ord.1 _ h).1
    · simp [h]
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb40 := K.ne_zero _ _ hb4.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb4p := hb4.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig e f t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig e f t
  have hc0 : I.cos (e + f * t) ≠ 0 := fun h => hb20 (by simp [tri.2.1, h])
  have hs0 : I.sin (e + f * t) ≠ 0 := fun h => hb40 (by simp [tri.1, h])
  have ht := Toolkit.hasDerivAt_fieldInterpretation_tan_linear trig tri.1 e f t hc0
  have hse := Toolkit.hasDerivAt_fieldInterpretation_sec_linear trig tri.2.1 e f t hc0
  refine (((((K.hasDerivAt_comp_div (f := fun v => a * I.fn UnaryOperation.sec (e + f * v)) hb2n.self_of_nhds
    (hse.const_mul _)).const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => b * I.tan (e + f * v))
    hb4p.self_of_nhds (ht.const_mul _))).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_two _ hb20, K.pow_add_one _ hb40]
  generalize P.pow (a * I.fn UnaryOperation.sec (e + f * t)) m = V
  generalize P.pow (b * I.tan (e + f * t)) n = W4
  simp only [tri.1, tri.2.1, tri.2.2.1] at *
  have hsc := trig.2.2 (e + f * t)
  generalize I.sin (e + f * t) = sn at *
  generalize I.cos (e + f * t) = cs at *
  generalize hz2 : a * cs⁻¹ = z2 at *
  generalize hz4 : b * (sn * cs⁻¹) = z4 at *
  clear trig
  generalize hw1 : m + n + -1 = w1 at *
  field_simp
  subst hw1 hz2 hz4
  clear hn1 hn2 hn3 hb20 hb40 hl1 tri hc0 hs0
  grind

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_trig_derivatives Toolkit.real_trig_quotients Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_trig_derivatives Toolkit.complex_trig_quotients
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | exact Or.inl ⟨RealCounterexample.real_root_ne_zero (by nlinarith), RealCounterexample.real_root_ne_zero (by nlinarith)⟩
              | exact Or.inl (RealCounterexample.real_pow_ne_zero _ (by nlinarith))
              | positivity))

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    obtain ⟨jm, hm⟩ := exists_even_int_eq_parameter K (n := "m") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.int 1) (.inv K (.var (m := "f") (by decide) (by decide))
      h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    refine ⟨hcos, hcos, 1, 1, 1, one_ne_zero, one_ne_zero, one_ne_zero, by rw [zpow_zero,
      zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 0, ?_, ?_⟩⟩
    · rw [ha, hb]; push_cast; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : 1 + I.tan u ^ 2 = N.monomial 0 0 (-2) 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have vsec : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 (-1) 0 := (congrArg (I.fn .sec) hφ).trans (by
          rw [A.sec_eq]
          simp [MonomialBases.monomial, hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_left (m := "m") K vsec hm (.of_equalValues (.pow (.app2 _ (S.var (by
      decide)) (.expression_to_variable (hT.trans hy.symm))) (S.var (by decide)) (by decide)))) (.pow K
      (.add_square_var K hy ⟨trivial, Int.cast_one⟩ q1) (.add (.half K (S.hasIntegerValue_variable (m := "m") hm (by
      decide)) (jm) (by ring)) (.mul (.lit (-1)) (.lit 1))))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution .real :=
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution .complex :=
  rubi04_01_00_02Rule019SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Substitutions whose integrand is a monomial in two functions -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.x rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.conditions rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.body rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.result
      rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.integrals rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.sec A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0A : env "a" ≠ 0 := h0a
    obtain ⟨jn, hn⟩ := exists_odd_int_eq_parameter K (m := "n") (hc _ (List.mem_of_getElem? (i := 0) rfl))
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.var (m := "a") (by decide) (by decide)) (.inv K (.var (m
      := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_sec_occurs A (by decide) hF
    have hsin : I.sin u ≠ 0 := left_ne_zero_of_mul (A.tan_eq u ▸ fun h => right_ne_zero_of_mul
      (K.base_ne_zero_of_pow_defined (m := "n") (e := (.app2 .mul (.var "b") (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))))) (by decide) hF) ((congrArg I.tan ((fr.arg _ (.update
      v)).2.trans (congrArg (fun w => env "e" + env "f" * w) (Function.update_self ..)))).trans h))
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.sec (P := P) A).square u hcos
    have hr0 : env "a" ≠ 0 := h0A
    refine ⟨hcos, (A.tan_eq u ▸ mul_ne_zero hsin (inv_ne_zero hcos)), (env "a"), (1), (I.fn .sec)
      u, hr0, one_ne_zero, (A.sec_eq u ▸ inv_ne_zero hcos), rfl, fun N ha hb hc' ht hφ => ⟨1, 0, ?_,
      ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * (I.fn .sec) u) ((I.fn .sec) u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * (I.fn .sec) u) "x" = (I.fn .sec) u :=
      (Function.update_self ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .sec (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = (I.fn .sec) u := congrArg ((I.fn .sec)) hφ
    have hq := (TrigPair.sec (P := P) A).square u hcos
    rw [← hc'] at hq
    have q1 : (-1) + (I.fn .sec) u ^ 2 = N.monomial 0 0 2 0 := N.eq_monomial_of_exponents (by
          simp only [zpow_ofNat]
          ring)
      hq
    have g1 : (env "a" * (I.fn .sec) u) = N.monomial 1 0 0 1 := by simp [MonomialBases.monomial, ha, ht]
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .mul (.var "a") (.app1 .sec (.app2 .add
      (.var "e") (.app2 .mul (.var "f") (.var "x"))))) = _ := (congrArg (fun w => (env "a" * (I.fn
      .sec) w)) hφ).trans g1
    have vtan : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2
      .mul (.var "f") (.var "x")))) = N.monomial 0 0 1 0 := (congrArg I.tan hφ).trans (by simp [MonomialBases.monomial,
      hc', mul_comm])
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_power_right (m := "n") K (evalWithPowers_mul_of_parameter_eq_one (hc _ (List.mem_of_getElem?
      (i := 7) rfl)) (by decide) vtan) hn (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "m" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (.pow K (.add_square_var K hy ⟨trivial, by simp only [evalWithPowers, Int.cast_neg, Int.cast_one]⟩ q1)
      (.half K (.add (S.hasIntegerValue_variable (m := "n") hn (by decide)) (.mul (.lit (-1)) (.lit 1))) (jn) (by
      ring)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution .real :=
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution .complex :=
  rubi04_01_00_02Rule018SecPowerTimesTanPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.conditions rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.body rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.result rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "b" = b at *
  obtain ⟨H1, H2, H3⟩ := hc
  obtain ⟨H4, ⟨H5, H6⟩, H7⟩ := hF
  replace H6 := H6.resolve_left (InterpretationLaws.not_exists_int_and_of_not_dvd 3 2 (by decide) (by norm_num))
  have hr1 := L.root_of_half _ _ 2 H6 (by push_cast; ring)
  have hp1 := L.pow_eq_of_half_integer_exponent (v := b * I.tan (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (b * I.tan
      (e + f * x)) 2 * (b * I.tan (e + f * x))) 1 H6
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hn1 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination b * h)
  have hn2 : I.sin (e + f * x) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero hn1
  have hn3 : a * I.sin (e + f * x) ≠ 0 := by
    rw [show a * I.sin (e + f * x) = a * I.sin (e + f * x) by ring]
    exact mul_ne_zero (H1) (hn2)
  have hp2 := L.pow_eq_of_half_integer_exponent (v := a * I.sin (e + f * x)) (e := 3 * 2⁻¹) (r := I.root (a * I.sin
      (e + f * x)) 2 * (a * I.sin (e + f * x))) 1 (L.root_pow _ _ H4 hn3)
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true] at H7 ⊢
  have hn4 : I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) ≠ 0 := by
    rw [show I.root (a * I.sin (e + f * x)) 2 * (a * I.sin (e + f * x)) = a * I.sin
        (e + f * x) * I.root (a * I.sin (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H1) (hn2)) ((L.root_ne_zero H4 hn3))
  have hn5 : b * f * I.root (b * I.tan (e + f * x)) 2 ≠ 0 := by
    rw [show b * f * I.root (b * I.tan (e + f * x)) 2 = b * f * I.root (b * I.tan
        (e + f * x)) 2 by ring]
    exact mul_ne_zero (mul_ne_zero (H3) (H2)) ((L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6)))
  refine ⟨⟨⟨H5, hr1⟩, Or.inr hp2.1, hn4⟩, ⟨⟨⟨H4, ⟨H5, hr1⟩, hn5⟩, pow_ne_zero _ (H3)⟩,
      fun _ => hn3, fun _ => FunctionHasDerivativeAt.tan L.fn H5 rfl, fun _ => (L.pow.ne_zero _ _ H6)⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((a * I.cos (e + f * x) * I.root (b * I.tan (e + f * x)) 2 ^ 2 + b * I.cos
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 ^ 2 - b * I.sin
      (e + f * x) ^ 2 * I.root (a * I.sin (e + f * x)) 2 ^ 2) / (I.cos (e + f * x) * I.sin
      (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root (b * I.tan
      (e + f * x)) 2 * b ^ 2)) (L.fn.tan_eq (e + f * x)) ?_
  refine eq_of_eq_add_mul_sub ((-I.root (a * I.sin (e + f * x)) 2) / (b * I.tan (e + f * x) * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ hr1
  refine eq_of_eq_add_mul_sub ((a) / (I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2 * b ^ 2)) hs1 ?_
  have hs2 := L.root_sq _ H4
  refine eq_of_eq_add_mul_sub ((-1) / (b * I.tan (e + f * x) * I.root (a * I.sin (e + f * x)) 2 * I.root
      (b * I.tan (e + f * x)) 2 * I.cos (e + f * x) ^ 2)) hs2 ?_
  refine eq_of_eq_add_mul_sub ((a) / (b * I.cos (e + f * x) * I.tan (e + f * x) * I.root (a * I.sin
      (e + f * x)) 2 * I.root (b * I.tan (e + f * x)) 2)) (L.fn.tan_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H5)
  have hx2 : I.root (a * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H4 hn3)
  have hx3 : I.root (b * I.tan (e + f * x)) 2 ≠ 0 := (L.root_ne_zero hr1 (L.pow.ne_zero _ _ H6))
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize I.root (b * X2) 2 = X3 at *
  generalize I.root (a * X1) 2 = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_real : rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.HoldsForAllExponents .real := rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws InterpretationLaws.real

theorem rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_complex : rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction.HoldsForAllExponents .complex := rubi04_01_00_02Rule007SqrtSinOverTanToThreeHalvesReduction_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.conditions rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.body rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.result rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨hq1, H1, H2, H3, H4, H5⟩ := hc
  obtain rfl : m = 1 - n := by linear_combination hq1
  obtain ⟨H6, H7, H8⟩ := hF
  have hp1 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a * I.sin (e + f * x)) (e := (1 - n) + -1) (r := P.pow (a * I.sin
      (e + f * x)) (1 - n) * (a * I.sin (e + f * x))⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow (b * I.tan
      (e + f * x)) n * ((b * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H8 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  refine ⟨⟨⟨⟨H6, H7, hp1.1⟩, mul_ne_zero (H2) (H3)⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H7 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a * I.sin (e + f * x)) (1 - n) * P.pow (b * I.tan
      (e + f * x)) n * I.cos (e + f * x))) / (I.sin (e + f * x) * I.tan (e + f * x) ^ 2))
      (L.fn.tan_eq (e + f * x)) ?_
  have hx1 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H7)
  have hn1 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H6) (by linear_combination a * h)
  have hn2 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (b * X2) n = X3 at *
  generalize P.pow (a * X1) (1 - n) = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize eD1 : 1 - n = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_real : rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.HoldsForAllExponents .real := (rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_of_laws InterpretationLaws.real).antiderivative_holds_of_no_integrals

theorem rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_complex : rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.HoldsForAllExponents .complex := (rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_of_laws
    InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting with
  id := rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.conditions rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.body
        rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.result rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate, rubi04_01_00_02Rule013SinPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hl1 : P.powDefined (a * I.sin (e + f * x)) n := Mo.powDefined_of_powDefined_not_int L.pow H1 Ho2
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerHasValue P (b / a) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerHasValue P (I.cos (e + f * x)) n ((P.pow (b * I.tan (e + f * x)) n)⁻¹ * (P.pow
      (a * I.sin (e + f * x)) n * P.pow (b / a) n)) := (Mo.mul (Mo.inv (PowerHasValue.of H3)) (Mo.mul
      (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp1 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n)⁻¹ *
      (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n)) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n)⁻¹ * (P.pow (a * I.sin (e + f * x)) n * P.pow (b / a) n) * (I.cos
      (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := b * I.tan (e + f * x)) (e := n + -1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))⁻¹) 1 (-1) H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := a * I.sin (e + f * x)) (e := n + -1) (r := P.pow (a * I.sin
      (e + f * x)) n * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.pow_eq_of_two_exponent_integer_shift (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) n) 1 1 0 H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  refine ⟨⟨hp5.1, hp1.1, mul_ne_zero (inv_ne_zero ((L.pow_ne H3))) (mul_ne_zero ((L.pow_ne hl1))
      ((L.pow_ne hc1.1)))⟩, ⟨⟨⟨hp1.1, H2, H3⟩, hl1, (L.pow_ne hl1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H2 rfl⟩, fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (b / a) n * f * n * ψ * (I.cos (e + f * x) - I.sin
      (e + f * x) * I.tan (e + f * x)))) / (I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq
      (e + f * x)) ?_
  have hc2 : PowerHasValue P (b / a) n _ := Mo.powerHasValue_const_mul_sq Ho1 (1 / a) hn2 (by
      first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (b / a) n (P.pow (b / a) n) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp6 := L.shift (v := b / a) (e := n) (r := P.pow (b / a) n) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) n ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) n ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn11 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) n = X6 at *
  generalize P.pow (b / a) n = X7 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_real : rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_02Rule013SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

def rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate : CalculusRule := { rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting with
  id := rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting.id ++ "Nondegenerate"
  conditions := [.or (.int (.var "n")) (.gt (.app2 .mul (.var "a") (.var "b")) (.int 0)), .or (.int
      (.var "n")) (.nint (.var "m"))] }

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (Mo : MonomialLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.conditions rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.body
        rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.result rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.integrals := by
  refine L.reduction_holds_of_pulled_out_factor (derivative% (InterpretationLaws.constantFactorRule rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate)) rfl
      (by decide) fun env hc x hF _ => ?_
  simp only [rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate, rubi04_01_00_02Rule014SinPowerTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers,
      DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "e" = e, env "f" = f, env "m" = m, env "b" = b, env "n" = n at *
  obtain ⟨Ho1, Ho2⟩ := hc
  obtain ⟨H1, H2, H3⟩ := hF
  have hp1 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1) (r := P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x))) 1 1 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hl1 : P.powDefined (a * I.sin (e + f * x)) (n + 1) := Mo.powDefined_of_powDefined_not_int L.pow H1 (exists_int_eq_or_of_integer_combination Ho2 Ho2 1 0 1
      (by push_cast; ring))
  have hn1 : a ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination I.sin (e + f * x) * h)
  have hn2 : 1 / a ≠ 0 := by
    rw [show 1 / a = (1) / (a) by (field_simp <;> ring)]
    exact div_ne_zero (one_ne_zero) (hn1)
  have hn3 : b ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination I.tan (e + f * x) * h)
  have hn4 : a * b ≠ 0 := by
    rw [show a * b = a * b by ring]
    exact mul_ne_zero (hn1) (hn3)
  have hc1 : PowerHasValue P (b / a) (n + 1) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hn7 : I.sin (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H1) (by linear_combination a * h)
  have hm1 : PowerHasValue P (I.cos (e + f * x)) (n + 1) ((P.pow (b * I.tan (e + f * x)) n * (b * I.tan
      (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a) (n + 1))) := (Mo.mul
      (Mo.inv hp1) (Mo.mul (PowerHasValue.of hl1) hc1)).congr (by
      have hz0 : a ≠ 0 := hn1; have hz1 : b ≠ 0 := hn3; have hz2 : I.sin (e + f * x) ≠ 0 :=
        hn7; simp only [L.fn.tan_eq]; first | ring1 | (field_simp <;> ring))
  have hp2 := L.shift (v := I.cos (e + f * x)) (e := n + 1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1))) 1 0 hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp3 := L.shift (v := I.cos (e + f * x)) (e := n + 1 + -1) (r := (P.pow (b * I.tan
      (e + f * x)) n * (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow
      (b / a) (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hp4 := L.shift (v := b * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (b * I.tan
      (e + f * x)) n) 1 0 H3 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a * I.sin (e + f * x)) (e := n + 1 + -1) (r := P.pow (a * I.sin
      (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 (-1) hl1 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp6 := L.pow_eq_of_two_exponent_integer_shift (v := a * I.sin (e + f * x)) (e := m + n) (r := P.pow (a * I.sin
      (e + f * x)) m * P.pow (a * I.sin (e + f * x)) (n + 1) * (a * I.sin (e + f * x))⁻¹) 1 1
      (-1) H1 hl1
      rfl (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp7 := L.shift (v := I.cos (e + f * x)) (e := n) (r := (P.pow (b * I.tan (e + f * x)) n *
      (b * I.tan (e + f * x)))⁻¹ * (P.pow (a * I.sin (e + f * x)) (n + 1) * P.pow (b / a)
      (n + 1)) * (I.cos (e + f * x))⁻¹) 1 (-1) hm1.1 rfl
      (by push_cast; ring) (by
          rw [hm1.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, and_true]
  have hn9 : b * P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := by
    rw [show b * P.pow (a * I.sin (e + f * x)) (n + 1) = P.pow (a * I.sin (e + f * x))
        (n + 1) * b by ring]
    exact mul_ne_zero ((L.pow_ne hl1)) (hn3)
  refine ⟨⟨hp6.1, hp7.1, mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero ((L.pow_ne H3))
      ((L.pow.ne_zero _ _ H3)))) (mul_ne_zero ((L.pow_ne hl1)) ((L.pow_ne hc1.1)))) (inv_ne_zero
      ((L.fn.tan_ne _ H2)))⟩, ⟨⟨⟨hp2.1, H2, hp1.1⟩, hl1, hn9⟩, fun _ => FunctionHasDerivativeAt.tan L.fn H2 rfl⟩,
      fun ψ => ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a * I.sin (e + f * x)) m * P.pow (b * I.tan
      (e + f * x)) n * b * I.cos (e + f * x) * I.tan (e + f * x) - P.pow (b / a)
      (n + 1) * a * I.cos (e + f * x) * f * n * ψ - P.pow (b / a) (n + 1) * a * I.cos
      (e + f * x) * f * ψ + P.pow (b / a) (n + 1) * a * f * n * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ + P.pow (b / a) (n + 1) * a * f * I.sin (e + f * x) * I.tan
      (e + f * x) * ψ) / (b * I.sin (e + f * x) * I.tan (e + f * x))) (L.fn.tan_eq (e + f * x)) ?_
  have hc2 : PowerHasValue P (b / a) (n + 1) _ := Mo.powerHasValue_const_mul_sq (exists_int_eq_or_of_integer_combination Ho1 Ho1 1 0 1 (by push_cast; ring))
      (1 / a) hn2 (by first | ring1 | (field_simp <;> ring)) L.pow hn4
  have hm2 : PowerHasValue P (b / a) (n + 1) (P.pow (b / a) (n + 1)) := hc2.congr (by
      have hz0 : b ≠ 0 := hn3; have hz1 : a ≠ 0 := hn1; first | ring1 | (field_simp <;> ring))
  have hp8 := L.shift (v := b / a) (e := n + 1) (r := P.pow (b / a) (n + 1)) 1 0 hm2.1 rfl
      (by push_cast; ring) (by
          rw [hm2.2] <;> simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat,
            pow_zero, pow_one, mul_one, one_mul])
  have hx1 : P.pow (a * I.sin (e + f * x)) (n + 1) ≠ 0 := (L.pow_ne hl1)
  have hx2 : P.pow (b * I.tan (e + f * x)) n ≠ 0 := (L.pow_ne H3)
  have hx3 : P.pow (b / a) (n + 1) ≠ 0 := (L.pow_ne hc1.1)
  have hx4 : I.cos (e + f * x) ≠ 0 := (L.fn.tan_ne _ H2)
  have hn12 : I.tan (e + f * x) ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by linear_combination b * h)
  generalize I.sin (e + f * x) = X1 at *
  generalize I.tan (e + f * x) = X2 at *
  generalize P.pow (a * X1) m = X3 at *
  generalize P.pow (b * X2) n = X4 at *
  generalize I.cos (e + f * x) = X5 at *
  generalize P.pow (a * X1) (n + 1) = X6 at *
  generalize P.pow (b / a) (n + 1) = X7 at *
  field_simp
  ring

theorem rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_real : rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate.HoldsForAllExponents .real :=
    rubi04_01_00_02Rule014SinPowerTimesTanPowerRewritingNondegenerate_holds_of_laws InterpretationLaws.real .real

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate) rfl [(.or (.ne (.var "b") (.int 0)) (.ne (.var "n") (.int 0)))]
    (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h1 := h (.int (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h2 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      have h3 := h (.ne (.var "n") (.int 0)) (by simp [rubi04_01_00_02Rule011SinPowerTimesTanPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule011SinPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule020SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule020SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule021SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule021SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule022SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule022SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule023SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule023SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule024SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule024SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction_holds_real_integer_exponents : rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule025SecPowerTimesTanPowerReduction, rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule025SecPowerTimesTanPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_complex : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_real : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm_holds_real_integer_exponents : rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "b") (.var "f")) (.var "m")) (.int 0))]
    (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm, rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h1 := h (.ne (.var "f") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h2 := h (.ne (.var "m") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      have h3 := h (.ne (.var "b") (.int 0)) (by simp [rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedForm])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi04_01_00_02Rule017SecPowerTimesTanPowerClosedFormNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution_holds_complex_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution, rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution_holds_real_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution, rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule008SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule008SinPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule009SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule009SinPowerTimesTanPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule010SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule010SinPowerTimesTanPowerReductionNondegenerate_holds_real

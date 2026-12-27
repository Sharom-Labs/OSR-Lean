module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_00_02.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.Sine
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.0.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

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

theorem rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts : rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_complex : rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

end

/-! Substitutions whose integrand is a monomial in two functions -/

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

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

theorem rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_complex : rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| (rubi04_01_00_02Rule001SinPowerTimesTanPowerClosedForm_holds_of_laws
    InterpretationLaws.complex).antiderivative_holds_of_no_integrals

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution_holds_complex_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution, rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution_holds_real_integer_exponents : rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitution, rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate]) (by simp)
    rubi04_01_00_02Rule002SinPowerTimesTanPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction_holds_complex : rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction_holds_real : rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate) rfl []
    (by simp [rubi04_01_00_02Rule005SinPowerTimesTanPowerReduction, rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate]) (by simp)
    rubi04_01_00_02Rule005SinPowerTimesTanPowerReductionNondegenerate_holds_real.off_all_cuts_real

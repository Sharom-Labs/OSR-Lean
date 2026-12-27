module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_05.StatedRules001To032
public import OSR.Toolkit.InverseHyperbolicSine
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.ReductionRules
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "g")) (.var "m")) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "f")) (.var "x"))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "e") (.var "g")) (.app2 .add (.var "m") (.int 2))) (.pow (.var "x") (.int 2)))) (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.int 1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.var "m"),
    .gt (.int 0) (.var "m"),
    .gt (.var "d") (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .root (.var "d") (.int 2))) (.app2 .add (.var "n") (.int 1))) (.int 0)]
  priority := 9929
  description := "RUBI 7.1.5 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n:8" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.5 u (a+b arcsinh(c x))^n.m#8"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_applies_somewhere_real :
    (∀ c ∈ rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions, c.Holds FieldInterpretation.real _root_.OSR.Toolkit.arcsinhSampleAssignment) ∧
    ∀ᶠ w in 𝓝 (2:ℝ), Defined FieldInterpretation.real (Function.update _root_.OSR.Toolkit.arcsinhSampleAssignment "x" w) rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body := by
  have one : intValue? (1:ℝ)=some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  constructor
  · norm_num [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.arcsinhSampleAssignment, one]
  · filter_upwards [lt_mem_nhds (by norm_num : (1:ℝ)<2)] with w hw
    norm_num [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, _root_.OSR.Toolkit.arcsinhSampleAssignment, one]
    constructor <;> positivity

set_option maxHeartbeats 800000 in
theorem rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.Holds .real := by
  apply reduction_holds_real_of_hasDerivAt rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.body (leftSummandOrSelf rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result)
    (rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.integrals[0]!).2 (leftFactorOfRightSummandOrOne rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.result) (by decide) (by decide) (by decide)
  intro env hcs t hF
  rcases hm : intValue? (env "m") with _|m
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _|n
  · have H := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).1 hm
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[0]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g2 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g3 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[3]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g5 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[5]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  have g6 := hcs _ (show rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate.conditions[6]! ∈ _ by simp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate])
  ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, em, en] at g0 g2 g3 g5 g6
  have mneg : m<0 := by exact_mod_cast g2
  have npos : 0<n := by exact_mod_cast g5
  have rootpos (w:ℝ) : 0<1+(env "c")^2*w^2 := by positivity
  have fac : env "d"+env "e"*t^2=env "d"*(1+(env "c")^2*t^2) := by rw [g0]; ring
  have roots := Real.sqrt_mul g3.le (1+(env "c")^2*t^2)
  have rd := (Real.sqrt_pos.2 g3).ne'
  have rr := (Real.sqrt_pos.2 (rootpos t)).ne'
  have rd2 := Real.sq_sqrt g3.le
  have rr2 := Real.sq_sqrt (rootpos t).le
  obtain ⟨H₁,H₂⟩ := (show (m<0 → env "f"+env "g"*t≠0) ∧ (n<0 → env "a"+env "b"*Real.arsinh (env "c"*t)≠0) by
    have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, em, en] at hh
    tauto)
  have u0 := H₁ mneg
  refine ⟨?_,?_,?_⟩
  · ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftFactorOfRightSummandOrOne, Defined, eval, FieldInterpretation.real, em, en]
    tauto
  · filter_upwards [hF] with v hv
    ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftSummandOrSelf, Defined, eval, FieldInterpretation.real, em, en] at hv ⊢
    have ux : env "f"+env "g"*v≠0 := by tauto
    grind only
  · ruleSimp [rubi07_01_05Rule014LinearPowerTimesSqrtQuadraticBinomialTimesPowerOfLinearInArcsinhReductionListCopyNondegenerate, leftSummandOrSelf, leftFactorOfRightSummandOrOne, eval, FieldInterpretation.real, em, en]
    have du := ((hasDerivAt_id' t).const_mul (env "g")).const_add (env "f")
    have dm := (hasDerivAt_zpow m _ (Or.inl u0)).comp t du
    have dq := (((hasDerivAt_id' t).pow 2).const_mul (env "e")).const_add (env "d")
    have da := ((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t
      ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))
    have dn := (hasDerivAt_zpow (n+1) _ (Or.inr (by omega))).comp t da
    apply (((dm.mul dq).mul dn).mul_const _).congr_deriv
    ruleSimp [Function.comp_apply, Pi.mul_apply, id_eq, mul_pow, add_sub_cancel_right]
    rw [zpow_eq_zpow_pred_mul_self (x:=env "f"+env "g"*t) (k:=m) (fun _ => u0),
      real_zpow_add_one_of_neg_imp_ne_zero (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (m:=n) (by omega)]
    generalize (env "f"+env "g"*t)^(m-1)=M
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^n=N
    generalize (env "a"+env "b"*Real.arsinh (env "c"*t))=A
    rw [fac, roots]
    generalize Real.sqrt (env "d")=D at rd rd2 ⊢
    generalize Real.sqrt (1+(env "c")^2*t^2)=R at rr rr2 ⊢
    repeat' casesm* _ ∧ _
    rw [g0]
    field_simp [*]
    grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.5 #7: rewriting as another integral. -/
theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions
      rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result
      rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, ho1, hi2, ho2, hi3, ho3, -, -, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho3n := oc.ne _ _ ho3
  have hbcn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + (c * x) ^ 2) hbc (fun x => by ring)
  have hbcr4 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + (c * x) ^ 2) 2 := hbcn.1
  have hbcs4 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + (c * x) ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + (c * x) ^ 2) 2) (-1) :=
    hbcn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbcr42 := ic.root_sq _ hbcr4.self_of_nhds
  have hbcs4u0 := ic.radicand_ne_zero_of_root_ne_zero hbcr4.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds)
  have hbcs40 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbcs4.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbcr4 hbcs4 h1
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) p = W2 at *
  generalize I.root (1 + (c * t) ^ 2) 2 = z1 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z2 at *
  generalize P.pow (f + g * t) m = W3 at *
  generalize hz1 : f + g * t = z1 at *
  generalize hz2 : d + c ^ 2 * d * t ^ 2 = z2 at *
  generalize hz4 : a + b * z2 = z4 at *
  field_simp

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real :=
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_01_05Rule013LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (S : PositiveScaleLaws I P)
    (ic : InverseFunctionDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.conditions rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.body rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.result rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.integrals := by
  refine L.reduction_holds (derivative% rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "d" = d, env "e" = e, env "p" = p,
      env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  obtain ⟨rfl, ⟨k1, rfl⟩, Ho1, ⟨k2, hi1⟩, Hg1, Hg2, ⟨k3, rfl⟩, Hg3, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : p = (k2 : 𝕜) + 1 / 2 := by linear_combination hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hr1 := L.root_of_half _ _ (k2 + 1) H8 (by push_cast; ring)
  have hn1 : c ^ 2 * x ^ 2 + 1 ≠ 0 := fun h => (L.pow.ne_zero _ _ H8) (by linear_combination d * h)
  have hb1 : (d + c ^ 2 * d * x ^ 2) ^ k2 = d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2 := by
    rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow]
  have hp2 := L.pow_eq_of_half_integer_exponent (v := d + c ^ 2 * d
      * x ^ 2) (e := (k2 : 𝕜) + 1 / 2) (r := I.root (d + c ^ 2 * d * x ^ 2) 2 * (d ^ k2 * (c ^ 2
      * x ^ 2 + 1) ^ k2)) k2 H8
      (by ring) (by rw [hb1])
  have hn2 : a + I.fn .arcsinh (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜)) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3) k3 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hz1 : d ^ (k2 + 1) = d ^ k2
      * d := zpow_eq_of_exponent_shift (n := k2) (L.root_of_pos _ Hg2).2 1 1 (by ring) (by simp only [zpow_ofNat,
      pow_one])
  have hz2 : (c ^ 2 * x ^ 2 + 1) ^ (k2 + 1) = (c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1) := zpow_eq_of_exponent_shift (n := k2) hn1 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹) (r := d ^ k2 * d * ((c ^ 2 * x ^ 2 + 1) ^ k2 * (c ^ 2
      * x ^ 2 + 1))) (k2 + 1) ((L.pow.ne_zero _ _ H8))
      (by push_cast; ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow, hz1, hz2])
  have hz3 : (a + I.fn .arcsinh (c * x) * b) ^ (k3 + 1) = (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x)
      * b) := zpow_eq_of_exponent_shift (n := k3) hn2 1 1 (by ring) (by simp only [zpow_ofNat, pow_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1) (r := (a + I.fn .arcsinh (c * x) * b) ^ k3
      * (a + I.fn .arcsinh (c * x) * b)) (k3 + 1) ((L.pow.ne_zero _ _ H10))
      (by push_cast; ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, hz3])
  have hz4 : (f + g * x) ^ (k1 - 1) = (f + g * x) ^ k1 * (f + g
      * x)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H7) 1 (-1) (by ring)
          (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp7 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + 1
      * 2⁻¹ + -1) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * I.fn .arcsinh (c
      * x)) (e := (k3 : 𝕜) + 1 + -1) (r := (a + I.fn .arcsinh (c * x)
      * b) ^ k3) k3 ((L.pow.ne_zero _ _ H10))
      (by ring) (by
      rw [show a + b * I.fn .arcsinh (c * x) = (a + I.fn .arcsinh (c * x) * b) by ring, ])
  have hp9 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜) + -1 * 1) (r := (f + g * x) ^ k1 * (f + g
      * x)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz4)
  have hp10 := L.pow_eq_of_zpow_eq (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) + 1 / 2 + -1 * 1
      * 2⁻¹) (r := d ^ k2 * (c ^ 2 * x ^ 2 + 1) ^ k2) k2 ((L.pow.ne_zero _ _ H8))
      (by ring) (by
      rw [show d + c ^ 2 * d * x ^ 2 = d * (c ^ 2 * x ^ 2 + 1) by ring, mul_zpow])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2, hp7.2, hp8.2, hp9.2, hp10.2]
  have hn3 : (k3 : 𝕜) + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 1 (by decide) Hg3 Hg3
      (by push_cast; linear_combination h)
  have hn4 : b * c * I.root d 2 * ((k3 : 𝕜) + 1) ≠ 0 := by
    rw [show b * c * I.root d 2 * ((k3 : 𝕜) + 1) = b * c * I.root d 2 * ((k3 : 𝕜) + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H5) (H6)) ((L.root_ne_zero (L.root_of_pos _ Hg2).1
        ((L.root_of_pos _ Hg2).2)))) (hn3)
  refine ⟨⟨⟨hp9.1, H9, hp5.1⟩, hp10.1⟩, ⟨⟨⟨⟨⟨hp1.1, hp4.1⟩, H9, hp5.1⟩, (L.root_of_pos _ Hg2).1,
      hn4⟩, (L.root_of_pos _ Hg2).1, hn4⟩, ⟨fun _ => FunctionHasDerivativeAt.arcsinh ic H9 rfl,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hq1 : I.root (d + c ^ 2 * d * x ^ 2) 2 = I.root d 2 * I.root (1 + (c
      * x) ^ 2) 2 := S.root_eq_mul_root_of_pos Hg2 ((Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1)) (by ring)
  refine eq_of_eq_add_mul_sub (-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1)) hq1 ?_
  have hs1 := L.root_sq (1 + (c
      * x) ^ 2) ((Eq.mp (congrArg (I.rootDefined · 2) (by ring)) (ic.arcsinh_root _ H9).1))
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * I.root d 2)) / I.root (1 + (c * x) ^ 2) 2) hs1 ?_
  have hs2 := L.root_sq d ((L.root_of_pos _ Hg2).1)
  refine eq_of_eq_add_mul_sub ((-((a + I.fn .arcsinh (c * x) * b) ^ k3 * (c ^ 2 * x ^ 2 + 1) ^ k2
      * d ^ k2 * (f + g * x) ^ k1 * (c ^ 2 * x ^ 2 + 1))) / (I.root (1 + (c * x) ^ 2) 2
      * I.root d 2)) hs2 ?_
  have hn5 : 1 + (c * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  have hx1 : I.root (1 + (c
      * x) ^ 2) 2 ≠ 0 := (L.root_ne_zero (Eq.mp (congrArg (I.rootDefined · 2) (by ring))
          (ic.arcsinh_root _ H9).1) hn5)
  have hx2 : I.root d 2 ≠ 0 := (L.root_ne_zero (L.root_of_pos _ Hg2).1 ((L.root_of_pos _ Hg2).2))
  have hx3 : f + g * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  have hn6 : (k3 : 𝕜) + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.fn .arcsinh (c * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (d + c ^ 2 * d * x ^ 2) 2 = X3 at *
  generalize d ^ k2 = X4 at *
  generalize (c ^ 2 * x ^ 2 + 1) ^ k2 = X5 at *
  generalize (a + X1 * b) ^ k3 = X6 at *
  generalize I.root (1 + (c * x) ^ 2) 2 = X7 at *
  generalize I.root d 2 = X8 at *
  generalize eD1 : f + g * x = D1 at *
  generalize eD2 : (k3 : 𝕜) + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_real : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .real := rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_complex : rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi07_01_05Rule016LinearPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhReduction_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end

end OSR.Rubi

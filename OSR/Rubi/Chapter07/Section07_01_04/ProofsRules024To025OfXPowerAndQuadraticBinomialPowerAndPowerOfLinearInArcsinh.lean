module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.PowerSplit
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n")))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 1) (.pow (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int (-1)))) (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.var "p")) (.int (-1))))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "n")) (.pow (.app1 .sinh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.var "m"))) (.pow (.app1 .cosh (.app2 .add (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.pow (.var "b") (.int (-1)))) (.app2 .mul (.var "x") (.pow (.var "b") (.int (-1)))))) (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)))))]
  substs := [("I1", (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))))]
  independent := ["a", "b", "c", "d", "e", "n", "m", "p"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .int (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)),
    .gt (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 2)) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.app2 .mul (.var "b") (.pow (.var "c") (.app2 .add (.var "m") (.int 1)))) (.int 0)]
  priority := 19373
  description := "RUBI 7.1.4 #21"
  provenance := provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:21" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#21"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_add_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_add_neg_one _root_.OSR.Toolkit.intValue_real_two_mul_add_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "ruleSimp" simpArgs (location)? : tactic
macro_rules
| `(tactic| ruleSimp [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
local macro "finishField" : tactic => `(tactic| field_simp [*] <;> ring)
local macro "basicGuard" : tactic =>
  `(tactic| (repeat' apply And.intro) <;> first | assumption | omega | positivity | tauto | linarith | skip)

set_option maxHeartbeats 1400000 in
theorem rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_real_of_local_scale rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.body (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals[0]!).2 (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrOne rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.result) (by decide)
  intro env hcs t hF
  dsimp only
  rcases hm : intValue? (env "m") with _|km
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hm] at hh
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hp : intValue? (env "p") with _|kp
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hp] at hh
  have ep := (intValue?_eq_some_iff _ _).1 hp
  rcases hn : intValue? (env "n") with _|kn
  · have hh := hF.self_of_nhds
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, Defined, eval, FieldInterpretation.real, hn] at hh
  have en := (intValue?_eq_some_iff _ _).1 hn
  have g0 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[0]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g0
  have g2 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[2]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g2
  have g4 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[4]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g4
  have g5 := hcs _ (show rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.conditions[5]! ∈ _ by simp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate])
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em, ep, en] at g5
  have hw := hF.self_of_nhds
  ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw
  repeat' casesm* _ ∧ _
  have vint : kn<0 → (env "a"+env "b"*Real.arsinh (env "c"*t)) ≠0 := by assumption
  have hb : env "b" ≠0 := by assumption
  have mpos : 0 < km := by exact_mod_cast g4
  have hc : env "c"≠0 := by
    intro zz
    have nz : (env "c")^(km+1) ≠0 := by assumption
    apply nz
    rw [zz, zero_zpow _ (by omega : km+1≠0)]
  have pint : 0 ≤ kp := by
    have hr : (-1:ℝ) < kp := by linarith only [g2]
    have hi : (-1:ℤ)<kp := by exact_mod_cast hr
    omega
  have phase := linear_inverse_apply_linear (env "a") (env "b") (Real.arsinh (env "c"*t)) hb
  have rad (w:ℝ) : 0 < 1+(env "c")^2*w^2 := by positivity
  have r0 := (Real.sqrt_pos.2 (rad t)).ne'
  have r2 := Real.sq_sqrt (rad t).le
  have hbase := Real.sinh_arsinh (env "c"*t)
  have hroot := Real.cosh_arsinh (env "c"*t)
  rw [mul_pow] at hroot
  have fac (w:ℝ) : env "d"+env "e"*w^2=env "d"*(1+(env "c")^2*w^2) := by rw [g0]; ring
  refine ⟨(env "b"*(env "c")^(km+1))⁻¹*(env "d")^kp,(env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹,?_,?_,?_,?_⟩
  · filter_upwards [hF] with w hw
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en] at hw ⊢
    repeat' casesm* _ ∧ _
    have wpos := rad w
    have wn := wpos.ne'
    have wp := zpow_ne_zero kp wn
    simp only [fac,mul_zpow]
    ruleSimp [wp,wn]
    basicGuard
  · have vnear : ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), kn<0 → u≠0 := by
      by_cases hz : kn<0
      · exact (eventually_ne_nhds (vint hz)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => False.elim (hz h)
    change ∀ᶠ u in 𝓝 (env "a"+env "b"*Real.arsinh (env "c"*t)), Defined FieldInterpretation.real (Function.update env "x" u) (rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate.integrals[0]!).2
    filter_upwards [vnear] with u hu
    ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en, hb]
    basicGuard
  · change HasDerivAt (fun w => env "a"+env "b"*Real.arsinh (env "c"*w)) ((env "b"*env "c")*(Real.sqrt (1+(env "c")^2*t^2))⁻¹) t
    apply (((((RealDerivatives.hasStrictDerivAt_arsinh _).hasDerivAt.comp t ((hasDerivAt_id' t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a"))).congr_deriv
    rw [mul_pow]
    ring
  · ruleSimp [rubi07_01_04Rule024XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhSubstitutionNondegenerate, leftFactorOrOne, Defined, eval, FieldInterpretation.real, em, ep, en,phase,hroot,hbase]
    rw [Toolkit.real_zpow_two_mul_add_one _ _ r0, r2, fac]
    simp only [mul_zpow]
    rw [real_zpow_add_one_of_neg_imp_ne_zero (x:=env "c") (m:=km) (fun _ => hc)]
    finishField

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (L : InterpretationLaws I P)
    (H : ∀ u p, P.powDefined u p → (¬∃ k : ℤ, p = k) → I.rootDefined u 2) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.conditions rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.body rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.result rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "p" = p, env "a" = a, env "b" = b, env "c" = c, env "n" = n at *
  have hD : P.powDefined (d + e * x ^ 2) p := by tauto
  have hr := H _ _ hD hc
  have h0 := L.pow.ne_zero _ _ hD
  have hn := L.root_ne_zero hr h0
  obtain ⟨a1, a2⟩ := L.alg.add _ p 2⁻¹ hD (L.root_pow _ 2⁻¹ hr h0)
  rw [one_mul, a2, L.pow_half _ h0]
  refine ⟨by tauto, ?_⟩
  generalize I.root (d + e * x ^ 2) 2 = r at *
  field_simp

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_real : rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .real := rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws InterpretationLaws.real root_defined_of_pow_defined_of_not_int_real

theorem rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_complex : rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi07_01_04Rule025XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArcsinhRewriting_holds_of_laws InterpretationLaws.complex root_defined_of_pow_defined_of_not_int_complex

end

end OSR.Rubi

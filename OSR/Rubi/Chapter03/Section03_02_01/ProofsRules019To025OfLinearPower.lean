module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_01.StatedRules001To025
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:18"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.var "g") (.pow (.var "d") (.int (-1)))) (.var "m"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p")) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.var "m") (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "A", "B", "n", "m", "mn", "p"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "p"),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g"))) (.int 0),
    .or (.gt (.var "p") (.int 0)) (.gt (.int (-1)) (.var "m")),
    .ne (.var "d") (.int 0)]
  priority := 19389
  description := "RUBI 3.2.1 #18"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p:18" "3 Logarithms/3.2.1 (f+g x)^m (A+B log(e ((a+b x) over (c+d x))^n))^p.m#18"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
set_option maxHeartbeats 900000
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.body (rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g3 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g3
  have g6 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[6]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g6
  have g8 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[8]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g8
  have g0 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g0
  have g2 := hc _ (show rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, i2,im] at g2
  rcases hm : intValue? (env "m") with _ | km
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hm] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  rcases hn : intValue? (env "n") with _ | kn
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hn] at H
  have en := (intValue?_eq_some_iff _ _).mp hn
  rcases hp : intValue? (env "p") with _ | kp
  · have H := hF.self_of_nhds
    rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real,hp] at H
  have ep := (intValue?_eq_some_iff _ _).mp hp
  have iK : intValue? (env "m"+1)=some (km+1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have iH : intValue? (env "m"+2)=some (km+2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have emn : env "mn"=-(kn:ℝ) := by linarith only [en,g0]
  have hmn : intValue? (env "mn")=some (-kn) := (intValue?_eq_some_iff _ _).2 (by rw [emn]; push_cast; rfl)
  have kpos : 0 < kn := by rw [en] at g2; exact_mod_cast g2
  have ht := hF.self_of_nhds
  rnorm [rubi03_02_01Rule019LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,hm,hn,hp,im,i2,iK,iH,hmn] at ht hF ⊢
  let a := env "a"; let b := env "b"; let c := env "c"; let d := env "d"
  let F (x : ℝ) := env "f"+env "g"*x
  let D (x : ℝ) := c+d*x
  let U (x : ℝ) := (a+b*x)*(D x)⁻¹
  let H (u : ℝ) := b-d*u
  let N := b*c-a*d
  let J := env "g"*d⁻¹
  let L (u : ℝ) := env "A"+env "B"*Real.log (env "e"*u^kn)
  change N≠0 at g3
  change d≠0 at g8
  have dn : D t≠0 := ht.2.1.1.2 kpos
  obtain ⟨hN,hu,der,_⟩ := moebius_hasDerivAt_and_tendsto_inverse a b c d t dn g3
  change H (U t)*D t=N at hN
  change H (U t)≠0 at hu
  have nearH : ∀ᶠ u in 𝓝 (U t), H u≠0 := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hu
  have nearD : ∀ᶠ w in 𝓝 t, D w≠0 := (show Continuous D by dsimp [D]; fun_prop).continuousAt.eventually_ne dn
  have idF : F t=J*D t := by dsimp only [F,J,D]; field_simp [g8]; dsimp only [c,d]; linear_combination g6
  have gm (neg : km<0) : env "g"≠0 := by
    intro zero
    have z : F t≠0 := by dsimp [F]; tauto
    exact z (by rw [idF]; simp [J,zero])
  have arg : env "e"*(a+b*t)^kn*(D t)^(-kn) = env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logp : 0<env "e"*(U t)^kn := by rw [←arg,zpow_neg]; exact ht.2.1.2
  have lognz : kp<0 → L (U t)≠0 := by dsimp [L]; rw [←arg,zpow_neg]; exact ht.2.2
  have nonU (h : kn<0) : U t≠0 := by intro z; simp [z, zero_zpow _ (show kn≠0 by omega)] at logp
  have nearU : kn<0 → ∀ᶠ u in 𝓝 (U t),u≠0 := fun h => continuousAt_id.eventually_ne (nonU h)
  have cp : ContinuousAt (fun u : ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ _ _ (or_iff_not_imp_left.2 (fun h => by by_contra! q; exact h (nonU q)))
  have ca : ContinuousAt (fun u : ℝ => env "e"*u^kn) (U t) := continuousAt_const.mul cp
  have nearLog := ca.tendsto.eventually (lt_mem_nhds logp)
  have cl : ContinuousAt L (U t) := continuousAt_const.add (continuousAt_const.mul (ca.log logp.ne'))
  have nearL : kp<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun h => cl.eventually_ne (lognz h)
  refine ⟨⟨fun _ => g3,g8,fun neg => ⟨gm neg,g8⟩⟩,nearD,
    ⟨⟨⟨nearU,nearLog⟩,nearL⟩,fun _ => nearH,nearH.mono (fun _ nz => zpow_ne_zero _ nz)⟩,_,der,?_⟩
  have conv : env "e"*(a+b*t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using arg
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  change F t^km*(L (U t))^kp = N^(km+1)*J^km*((L (U t))^kp*((H (U t))^(km+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [idF,←hN]
  simp only [mul_zpow,zpow_add₀ hu,zpow_add₀ dn,zpow_ofNat]
  field_simp [hu,dn,zpow_ne_zero km hu]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.1 #21: rewriting as the same integral. -/
theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.conditions
      rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.body rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.result
      rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_02_01Rule022LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_01Rule024LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H10, ⟨⟨H11, H12⟩, H13⟩, H14⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H11)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H12) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H13 H14 ⊢
  exact ⟨H10, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H12))⟩, H13⟩, H14⟩

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule023LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "m" = m, env "A" = A, env "B" = B, env "e" = e,
      env "u0" = u0, env "u1" = u1, env "n" = n, env "v0" = v0, env "v1" = v1, env "mn" = mn,
      env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨H9, ⟨⟨H10, H11⟩, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H11) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H11)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H11))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H12 H13 ⊢
  exact ⟨H9, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H11))⟩, H12⟩, H13⟩

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_01Rule025LinearPowerTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_02_02.StatedRules001To019
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 3.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate"; legacyId := some "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:8"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "h") (.app2 .mul (.var "i") (.var "x"))) (.var "q"))) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.app2 .mul (.var "e") (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "mn")))))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.app2 .add (.var "q") (.int 1))) (.pow (.app2 .mul (.var "i") (.pow (.var "d") (.int (-1)))) (.var "q"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "b") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "g"))) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.var "d") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")))) (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "A") (.app2 .mul (.var "B") (.app1 .ln (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))))) (.var "p"))) (.pow (.pow (.app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "x"))) (.app2 .add (.app2 .add (.var "m") (.var "q")) (.int 2))) (.int (-1)))))]
  substs := [("I1", (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "g", "h", "i", "A", "B", "n", "m", "mn", "p", "q"]
  conditions := [.eq (.app2 .add (.var "n") (.var "mn")) (.int 0),
    .int (.var "n"),
    .gt (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "m"),
    .int (.var "q"),
    .int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "d") (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "i"))) (.int 0),
    .ne (.var "d") (.int 0)]
  priority := 19066
  description := "RUBI 3.2.2 #8"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p:8" "3 Logarithms/3.2.2 (f+g x)^m (h+i x)^q (A+B log(e ((a+b x) over (c+d x))^n))^p.m#8"

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_intCast
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rn" simpArgs (location)? : tactic
macro_rules
| `(tactic| rn [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

set_option maxHeartbeats 450000 in
theorem rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate_holds_real_integer_exponents : rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.body (rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.integrals[0]!).2 (rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.substs[0]!).2 (leftFactorOrSelf rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  rcases hm : intValue? (env "m") with _|km
  · have ht := hF.self_of_nhds
    rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real, hm] at ht
  have em := (intValue?_eq_some_iff _ _).1 hm
  rcases hn : intValue? (env "n") with _|kn
  · have ht := hF.self_of_nhds
    rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real, hn] at ht
  have en := (intValue?_eq_some_iff _ _).1 hn
  rcases hq : intValue? (env "q") with _|kq
  · have ht := hF.self_of_nhds
    rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real, hq] at ht
  have eq := (intValue?_eq_some_iff _ _).1 hq
  rcases hp : intValue? (env "p") with _|kp
  · have ht := hF.self_of_nhds
    rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real, hp] at ht
  have ep := (intValue?_eq_some_iff _ _).1 hp
  have gnm := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[0]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gnm
  have gn := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[2]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gn
  have gN := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[3]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gN
  have gp := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[7]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gp
  have gI := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[8]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gI
  have gd := hc _ (show rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions[9]! ∈ rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate.conditions by simp [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate])
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep] at gd
  have emn : env "mn" = (-kn:ℤ) := by push_cast; linarith only [gnm]
  have imn : intValue? (-(kn:ℝ))=some (-kn) := (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)
  have iq : intValue? ((kq:ℝ)+1)=some (kq+1) := (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)
  have imq : intValue? (((km:ℝ)+kq)+2)=some (km+kq+2) := (intValue?_eq_some_iff _ _).2 (by push_cast; rfl)
  let D := fun w:ℝ => env "c"+env "d"*w
  let X := fun w:ℝ => env "a"+env "b"*w
  let U := fun w:ℝ => X w*(D w)⁻¹
  let H := fun u:ℝ => env "b"+ -(env "d"*u)
  let N := env "b"*env "c"+ -(env "a"*env "d")
  let G := fun w:ℝ => env "f"+env "g"*w
  let L := fun u:ℝ => env "b"*env "f"+ -(env "a"*env "g")+ (env "c"*env "g"+ -(env "d"*env "f"))*u
  let A := fun w:ℝ => env "h"+env "i"*w
  have ht := hF.self_of_nhds
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep,emn,imn,gn] at ht
  have dNear : ∀ᶠ w in 𝓝 t, D w≠0 := by
    filter_upwards [hF] with w hw
    rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep,emn,imn,gn] at hw
    clear * - hw gn
    tauto
  have dn := dNear.self_of_nhds
  have no : N≠0 := gN
  obtain ⟨ch1,ch2,du,_,_⟩ := moebius_hasDerivAt_and_tendsto_inverse (env "a") (env "b") (env "c") (env "d") t dn (by simpa only [sub_eq_add_neg] using no)
  have eqH : H (U t)*D t=N := ch1
  have nzH : H (U t)≠0 := ch2
  have der : HasDerivAt U (N*(D t^2)⁻¹) t := du
  have eqL : L (U t) = G t*H (U t) := by
    dsimp only [L,G,H,U]; field_simp [dn]; dsimp [D,X]; ring
  have eqA : A t = (env "i"*(env "d")⁻¹)*D t := by
    dsimp [A,D]; field_simp [gd]; linear_combination gI
  have iGuard : kq<0 → env "i"≠0 := by
    intro neg hz
    have hh : A t≠0 := (by clear * - ht; tauto : kq<0 → A t≠0) neg
    apply hh; rw [eqA,hz]; simp
  have nearH := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne nzH
  have nearL : km<0 → ∀ᶠ u in 𝓝 (U t), L u≠0 := fun neg =>
    (show Continuous L by dsimp [L]; fun_prop).continuousAt.eventually_ne (by rw [eqL]; exact mul_ne_zero ((by clear * - ht; tauto : km<0 → G t≠0) neg) nzH)
  have logEq : env "e"*(X t)^kn*(D t)^(-kn)=env "e"*(U t)^kn := by dsimp [U]; rw [mul_zpow,inv_zpow,zpow_neg]; ring
  have logpos : 0 < env "e"*(U t)^kn := by rw [←logEq,zpow_neg]; clear * - ht; tauto
  have zGuard : kn<0 → U t≠0 := by
    intro ng hz
    have z := logpos
    rw [hz, zero_zpow _ (by omega : kn≠0),mul_zero] at z
    exact (lt_irrefl _ z)
  have contpow : ContinuousAt (fun u:ℝ => u^kn) (U t) :=
    continuousAt_zpow₀ (U t) kn (by by_cases z : U t = 0; exact Or.inr (by by_contra! hk; exact zGuard hk z); exact Or.inl z)
  have nearLog : ∀ᶠ u in 𝓝 (U t), 0<env "e"*u^kn :=
    (show ContinuousAt (fun u:ℝ => env "e"*u^kn) (U t) from continuousAt_const.mul contpow).tendsto.eventually (lt_mem_nhds logpos)
  have nearI : kn<0 → ∀ᶠ u in 𝓝 (U t), u≠0 := fun neg => eventually_ne_nhds (zGuard neg)
  rn [rubi03_02_02Rule009TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,em,en,eq,ep,emn,imn,gn,leftFactorOrSelf,iq,imq]
  refine ⟨⟨fun _ => no,gd,fun h => ⟨iGuard h,gd⟩⟩,dNear,
    ⟨⟨nearL,⟨nearI,nearLog⟩,fun h => False.elim (by omega)⟩,fun _ => nearH,nearH.mono (fun _ h => zpow_ne_zero _ h)⟩,_,der,?_⟩
  have conv : env "e"*(X t)^kn*((D t)^kn)⁻¹=env "e"*(U t)^kn := by simpa only [zpow_neg] using logEq
  rw [show env "e"*(env "a"+env "b"*t)^kn*((env "c"+env "d"*t)^kn)⁻¹ = _ from conv]
  let Y := (env "A"+env "B"*Real.log (env "e"*(U t)^kn))^kp
  change G t^km*A t^kq*Y = N^(kq+1)*(env "i"*(env "d")⁻¹)^kq*((L (U t)^km*Y)*(H (U t)^(km+kq+2))⁻¹)*(N*(D t^2)⁻¹)
  rw [eqA,eqL]
  exact moebius_substitution_powers_identity _ _ _ _ _ _ km kq dn nzH eqH

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 3.2.2 #11: rewriting as the same integral. -/
theorem rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.conditions
      rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.body rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.result
      rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "i" = i, env "m" = m, env "n" = n, env
    "p" = p, env "q" = q at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi03_02_02Rule012TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_real : rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated_holds_complex : rubi03_02_02Rule014TwoLinearPowersTimesPowerOfLinearInLogOfPowerOfQuotientOfLinearByLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "q" = q,
      env "A" = A, env "B" = B, env "e" = e, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "d" = d, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10, H11⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H12, H13⟩, ⟨⟨H14, H15⟩, H16⟩, H17⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := a + b * x) (e := (k1 : 𝕜)) (r := (a + b
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H14)
      (by ring) (rfl)
  have hz1 : (c + d * x) ^ (-k1) = ((c + d
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H15) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := -(k1 : 𝕜)) (r := ((c + d
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := c + d * x) (e := (k1 : 𝕜)) (r := (c + d
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H15))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H16 H17 ⊢
  exact ⟨⟨H12, H13⟩, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H15))⟩, H16⟩, H17⟩

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule013TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.conditions rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.body rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.result rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_zero] at hc hF ⊢
  generalize env "w0" = w0, env "w1" = w1, env "m" = m, env "y0" = y0, env "y1" = y1, env "q" = q,
      env "A" = A, env "B" = B, env "e" = e, env "u0" = u0, env "u1" = u1, env "n" = n,
      env "v0" = v0, env "v1" = v1, env "mn" = mn, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, Hg1, H1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : mn = -(k1 : 𝕜) := by linear_combination hq1
  obtain ⟨⟨H11, H12⟩, ⟨⟨H13, H14⟩, H15⟩, H16⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := u0 + u1 * x) (e := (k1 : 𝕜)) (r := (u0 + u1
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H13)
      (by ring) (rfl)
  have hz1 : (v0 + v1 * x) ^ (-k1) = ((v0 + v1
      * x) ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H14) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := -(k1 : 𝕜)) (r := ((v0 + v1
      * x) ^ k1)⁻¹) (-k1) (L.pow.ne_zero _ _ H14)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := v0 + v1 * x) (e := (k1 : 𝕜)) (r := (v0 + v1
      * x) ^ k1) k1 ((L.pow.ne_zero _ _ H14))
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true] at H15 H16 ⊢
  exact ⟨⟨H11, H12⟩, ⟨⟨hp1.1, hp3.1, (zpow_ne_zero k1 (L.pow.ne_zero _ _ H14))⟩, H15⟩, H16⟩

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_real : rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .real := rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_complex : rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_02_02Rule015TwoLinearPowersTimesPowerOfLinearInLogOfTwoLinearPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

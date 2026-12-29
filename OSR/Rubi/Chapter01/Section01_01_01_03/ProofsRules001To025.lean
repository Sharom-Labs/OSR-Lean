module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsVersion4_16Rules049To069
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To024WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules025To056WithPowersOfLinear
public import OSR.Toolkit.LinearPowerRuleCopies
public import OSR.Toolkit.ReductionFormula
import Aesop.Frontend.Tactic
import Aesop.Main
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsExpansionsRefutedAtProportionalFactors -- shake: keep (export discovers the refutations here)
import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.SampleValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]
open Lean.Parser.Tactic
local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws_integer_exponents (I : FieldInterpretation K) : ReductionHolds I "x"
    rubi01_01_01_03Rule001ThreeLinearPowersRewriting.conditions rubi01_01_01_03Rule001ThreeLinearPowersRewriting.body rubi01_01_01_03Rule001ThreeLinearPowersRewriting.result rubi01_01_01_03Rule001ThreeLinearPowersRewriting.integrals := by
  apply Toolkit.holds_of_residual_obligations
  intro env guards t source
  have E0 : ((env "b"*env "c")+(env "a"*env "d"))=0 := by
    have H := (guards (.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int (0))) (by simp [rubi01_01_01_03Rule001ThreeLinearPowersRewriting])).2.2
    simpa [eval] using H
  have E1 : env "n"=env "m" := by
    have H := (guards (.eq (.var "n") (.var "m")) (by simp [rubi01_01_01_03Rule001ThreeLinearPowersRewriting])).2.2
    simpa [eval] using H
  rcases hm : I.toInt? (env "m") with _|jm
  · have H := source.self_of_nhds
    normalise [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,Defined,eval,E1,hm] at H
  have vm := (I.toInt?_eq _ _).1 hm
  rcases hp : I.toInt? (env "p") with _|jp
  · have H := source.self_of_nhds
    normalise [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,Defined,eval,E1,hp] at H
  have vp := (I.toInt?_eq _ _).1 hp
  have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
  have i3 : I.toInt? (3:K)=some 3 := (I.toInt?_eq _ _).2 (by norm_num)
  have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
  have factor (z:K) : ((env "a"*env "c")+(env "b"*env "d"*(z^2)))=(env "a"+(env "b"*z))*(env "c"+(env "d"*z)) := by
    linear_combination -z*E0
  refine ⟨?_,?_⟩
  · filter_upwards [source] with z hz
    normalise [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,Defined,eval,E1,hm,hp,i2,i3,i4] at hz
    normalise [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,Defined,eval,E1,hm,hp,i2,i3,i4,factor,mul_eq_zero] 
    all_goals aesop
  · normalise [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,Defined,eval,E1,hm,hp,i2,i3,i4,factor,mul_zpow]

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_real_integer_exponents : rubi01_01_01_03Rule001ThreeLinearPowersRewriting.Holds .real := rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_complex_integer_exponents : rubi01_01_01_03Rule001ThreeLinearPowersRewriting.Holds .complex := rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #25 fails over `ℝ` at `m = -2`, `n = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Rule025ThreeLinearPowersClosedForm_not_holds_real : ¬rubi01_01_01_03Rule025ThreeLinearPowersClosedForm.HoldsForAllExponents .real := by
  intro h
  have hΦ := RealCounterexample.closed_result_defined_at_one
    rubi01_01_01_03Rule025ThreeLinearPowersClosedForm h
    (fun s => if s = "m" ∨ s = "n" then -2 else 1)
    (by real_defined [rubi01_01_01_03Rule025ThreeLinearPowersClosedForm])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Rule025ThreeLinearPowersClosedForm, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Rule025ThreeLinearPowersClosedForm] at hΦ

/-- 1.1.1.3 #13 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion.HoldsOffAllCuts .real
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansion] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.1.3 #16 fails over `ℝ` at `p = 1 / 2`, with `1` for every other parameter: the integrand
is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion_not_holds_real : ¬rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion h (by simp [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, List.lookup])
    (fun s => if s = "p" then 1 / 2 else 1)
    (by real_defined [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, h0, h0.ne', pow_pos h0 2, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational])
  real_defined [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, Toolkit.real_toInt_odd_halves_ne_some, Toolkit.sample_exponents_are_rational] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #3: rewriting as the same integral. -/
theorem rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule003LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #4: rewriting as the same integral. -/
theorem rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.conditions
      rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.body rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.result
      rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n, env
    "p" = p, env "q" = q at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_real : rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_complex : rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule004LinearTimesXPowerTimesLinearPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #12: rewriting as the same integral. -/
theorem rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.conditions
      rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.body rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.result
      rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated_holds_real : rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated_holds_complex : rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule012LinearPowerOverTwoLinearsUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.3 #18: rewriting as the same integral. -/
theorem rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.conditions
      rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.body rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.result
      rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated_holds_real : rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated_holds_complex : rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule018ThreeLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1113c2` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm with
    id := rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.var "f")) (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2))) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.app2 .add (.var "n") (.int 1))) (.app2 .mul (.app2 .mul (.var "c") (.var "f")) (.app2 .add (.var "p") (.int 1)))))) (.int 0)] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #2: closed form. -/
theorem rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.conditions
      rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.body
        rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate, rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_real : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_complex : rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule002LinearTimesTwoLinearPowersClosedFormNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1113c9` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 2)) (.int 0)] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #9: rewriting as another integral. -/
theorem rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : n + p + 2 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule009LinearTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1113c14` with the conditions `b ≠ 0` and `d ≠ 0`. -/
def rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction with
    id := rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "p") (.int 1)] ++ [.ne (.var "b") (.int 0), .ne (.var
      "d") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #14: lowering `p` by 2. -/
theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.body
        rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.result
      rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + -1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (e + f * t) (p + (-2)) = P.pow (e + f * t) p / (e + f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) (p + (-2)) = W2 at *
  generalize P.pow (e + f * t) p = W3 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : p + -1 = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule014LinearPowerOverTwoLinearsReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.1.3 #6: raising `p` by 1. -/
theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.conditions
      rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.body
        rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.result
      rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hk1, hn1, hk2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : c * f + -(d * e) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction_holds_real : rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction_holds_complex : rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule006LinearTimesTwoLinearPowersReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1113c15` with the conditions `b e - a f ≠ 0` and `d e - c f ≠ 0`. -/
def rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction with
    id := rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "c") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #15: raising `p` by 1. -/
theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.conditions
      rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.body
        rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.result
      rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate, rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => e + f * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1]
  clear hba hbb hd1 h1 hp1
  generalize P.pow (e + f * t) (p + 1) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : d * e + -(c * f) = w2 at *
  generalize hw3 : p + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate_holds_real : rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate_holds_complex : rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule015LinearPowerOverTwoLinearsReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1113c20` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction with
    id := rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .add (.var "n") (.var "p")) (.int 3)) (.int 0)] ++ [.ne (.var "d") (.int 0), .ne (.var
      "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #20: rewriting as another integral. -/
theorem rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2, hn3⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((((hasDerivAt_id' t).const_mul _).const_add _).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + 1) = W1 at *
  generalize P.pow (e + f * t) (p + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (e + f * t) p = W4 at *
  generalize hz1 : c + d * t = z1 at *
  generalize hz2 : e + f * t = z2 at *
  generalize hw1 : n + p + 3 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_03Rule020LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1113c13` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionCopy with
    id := "integration.rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate"
    conditions := rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionCopy.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #13: splitting into two integrals. -/
theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.body
        rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.result
      rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨ho1, ho2, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho12n := oc.ne _ _ (oc.trans _ _ _ ho1 ho2)
  have ho2n := oc.ne _ _ ho2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (e + f * t) (p + (-1)) = P.pow (e + f * t) p / (e + f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hd1 h1 h2 hp1
  generalize P.pow (e + f * t) (p + (-1)) = W1 at *
  generalize P.pow (e + f * t) p = W2 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule013LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1113c16` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion with
    id := rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion.id ++ "Nondegenerate"
    conditions := [.nint (.var "p")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #16: splitting into two integrals. -/
theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.conditions
      rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.body
        rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.result
      rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate, rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hn1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * x = 0 ∨ P.powDefined (a + b * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * x = 0 ∨ P.powDefined (c + d * x) (-1) := by
    filter_upwards [hba, hbb] with x hba hbb
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := hbb.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  clear hba hbb h1 h2
  generalize P.pow (e + f * t) p = W1 at *
  generalize hz1 : e + f * t = z1 at *
  generalize hz3 : a + b * t = z3 at *
  generalize hz4 : c + d * t = z4 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz1 hz3 hz4
  grind

theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate_holds_real : rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate_holds_complex : rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Rule016LinearPowerOverTwoLinearsExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Toolkit.quotientOfVariables _root_.OSR.Toolkit.linearRemainderAfterDivision _root_.OSR.Toolkit.linearRemainderCombinationOfIntegrals
  _root_.OSR.Toolkit.exponentPlusOne _root_.OSR.Toolkit.exponentMinusOne _root_.OSR.Toolkit.linearExpression _root_.OSR.Toolkit.powerMPlusOneOfLinearAB
  _root_.OSR.Toolkit.productOfLinearPowersNAndP _root_.OSR.Toolkit.reciprocalOfBTimesMPlusOne _root_.OSR.Toolkit.threeLinearPowersByPartsBoundaryTerm _root_.OSR.Toolkit.derivativeOfLinearPower
  _root_.OSR.Toolkit.threeLinearPowersByPartsRemainingIntegrand _root_.OSR.Toolkit.negativeReciprocalOfBTimesMPlusOne _root_.OSR.Rubi.rubi01_01_01_03Version4_16Rule030ThreeLinearPowersReductionByPartsForm _root_.OSR.Toolkit.productOfLinearPowersMNMinusOneP
  _root_.OSR.Toolkit.cTimesFirstPlusDTimesSecondIntegral _root_.OSR.Toolkit.integrandsOfLinearFactorSplit _root_.OSR.Toolkit.productOfThreeLinearPowers _root_.OSR.Toolkit.integrandsWithMiddleLinearPowerLowered
  _root_.OSR.Rubi.Section01_01_01_03.integrandsLoweringFirstExponent _root_.OSR.Toolkit.linearABTimesLinearPowersKAndP
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- Release #1: `(a + b x) (c + d x) = a c + b d x^2` when `b c + a d = 0`. -/
theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule001ThreeLinearPowersRewriting.conditions rubi01_01_01_03Rule001ThreeLinearPowersRewriting.body
      rubi01_01_01_03Rule001ThreeLinearPowersRewriting.result rubi01_01_01_03Rule001ThreeLinearPowersRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule001ThreeLinearPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  obtain ⟨hrel, rfl, k, hk⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hA, hC⟩, hE⟩ := hF
  have factor (x : 𝕜) : a * c + b * d * x ^ 2 = (a + b * x) * (c + d * x) := by
    linear_combination -x * hrel
  have hQ : ∀ᶠ x in 𝓝 t, P.powDefined (a * c + b * d * x ^ 2) k := by
    filter_upwards [hA, hC] with x h₁ h₂
    exact K.int_defined _ k (factor x ▸ mul_ne_zero (K.ne_zero _ _ h₁) (K.ne_zero _ _ h₂))
  refine ⟨⟨hQ, hE⟩, fun Φ h => ?_⟩
  rwa [K.pow_int, factor, mul_zpow, ← K.pow_int, ← K.pow_int] at h

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_real : rubi01_01_01_03Rule001ThreeLinearPowersRewriting.HoldsForAllExponents .real :=
  rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_off_all_cuts : rubi01_01_01_03Rule001ThreeLinearPowersRewriting.HoldsOffAllCuts .complex :=
  rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_complex : rubi01_01_01_03Rule001ThreeLinearPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction with
  id := rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, Ho1, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : n + 1 ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 1 0 0
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' => Ho1'
      (by linear_combination 1 * h0))
  have hn2 : c * f - d * e ≠ 0 := fun h => H6 (by linear_combination h)
  have hn3 : d ^ 2 * (d * e + -1 * c * f) * (n + 1) ≠ 0 := by
    rw [show d ^ 2 * (d * e + -1 * c * f) * (n + 1) = (-1) * (n + 1) * d ^ 2 * (c * f - d
        * e) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (pow_ne_zero _ H2)) (hn2)
  refine ⟨⟨hp1.1, H8⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : d * e + -1 * c * f ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : n + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : d * e + -1 * c * f = D1 at *
  generalize eD2 : n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real .real

theorem rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Rule019LinearSquaredTimesTwoLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex .complex

/-- `rubi01_01_01_03Rule024ThreeLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule024ThreeLinearPowersReduction with
  id := rubi01_01_01_03Rule024ThreeLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule024ThreeLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)]}

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.result rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule024ThreeLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "e" = e, env "f" = f, env "p" = p at *
  obtain ⟨hq1, Hg1, H1, H2, H3, H4, H5, H6, H7⟩ := hc
  obtain rfl : m = -n - p - 2 := by linear_combination hq1
  obtain ⟨⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1) (r := P.pow (a + b
      * x) (-n - p - 2) * (a + b * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := (-n - p - 2) + 1 + -1) (r := P.pow (a + b
      * x) (-n - p - 2)) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp6 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2]
  have hn1 : a * f - b * e ≠ 0 := fun h => H7 (by linear_combination h)
  have hn2 : n + p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination -1 * h)
  have hn3 : ((-n - p - 2) + 1) * (b * e + -1 * a * f) ≠ 0 := by
    rw [show ((-n - p - 2) + 1) * (b * e + -1 * a * f) = (a * f - b * e) * (n + p + 1) by ring]
    exact mul_ne_zero (hn1) (hn2)
  refine ⟨⟨⟨hp1.1, hp6.1⟩, H10⟩, ⟨⟨⟨⟨hp1.1, H9⟩, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H9)
  have hn4 : (-n - p - 2) + 1 ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : b * e + -1 * a * f ≠ 0 := fun h => hn1 (by linear_combination -h)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize P.pow (a + b * x) (-n - p - 2) = X3 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : (-n - p - 2) + 1 = D2 at *
  generalize eD3 : b * e + -1 * a * f = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
    rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Rule024ThreeLinearPowersReductionNondegenerate_holds_of_laws InterpretationLaws.complex

end

/-! ### The copy of rule 70, over ℂ -/

section
open OSR OSR.Calculus

/-- 1.1.1.3 #21 has the statement of 1.1.1.3 #70, which fails over ℝ. -/
theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_real : ¬rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.HoldsForAllExponents .real :=
  rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_real

/-- 1.1.1.3 #21 has the statement of 1.1.1.3 #70, which fails over ℂ. -/
theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_off_all_cuts : ¬rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.HoldsOffAllCuts .complex :=
  rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm_not_holds_off_all_cuts

/-- Rule 70 of the list has the same integrand, conditions and antiderivative. -/
def rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate : CalculusRule := { rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm with
  id := rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedForm.id ++ "AwayFromBranchCutsNondegenerate"
  conditions := rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.conditions
  offCutComplex := rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.offCutComplex
  description := rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.description }

def rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.heads : List HeadSemantics := []

/-- Instance: `a = 2`, `b = c = d = f = 1`, `e = 3`, at `x = 0`. -/
theorem rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts : rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.HoldsOffAllCutsWithHeads rubi01_01_01_03Rule021OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate.heads .complex :=
  rubi01_01_01_03UnreleasedRule070OneOverProductOfCubeRootOfLinearAndLinearToTwoThirdsAndLinearClosedFormAwayFromBranchCutsNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

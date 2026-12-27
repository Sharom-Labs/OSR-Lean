module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_04.StatedRules001To065
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.BinomialConditions
import OSR.Toolkit.NonintegerFractions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨-, k, hk⟩ := hcs
  obtain ⟨⟨hX, hA⟩, hC⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds; have hC0 := hC.self_of_nhds
  refine ⟨⟨⟨by rw [hk']; exact K.defined_intCast_nhds_of_ne_zero hT2 k, K.defined_affine_nhds hA0⟩,
    K.defined_affine_nhds hC0⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, K.pow_two, zpow_add₀ hT, zpow_one, zpow_mul,
    zpow_two, pow_two]
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A, P.pow (c + d * P.pow t 2) q = C
  field_simp

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)

/-- The extra guard is necessary even for pointwise definedness of the
original output; at m = 1 the interpreter allows the zero scale. -/
theorem Section01_01_02_04.b_ne_zero_or_m_eq_one_of_result_defined (I : FieldInterpretation K) (env : String → K) (guards : ∀ g∈rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.conditions, g.Holds I env)
    (ok : Defined I env rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution.result) : env "b"≠0 ∨ env "m"=1 := by
  obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
  by_cases b0 : env "b"=0
  · right
    by_cases hj : j=0
    · simpa [hj] using val
    · have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by simp)
      simp [rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution,Defined,eval,im,half,b0,zero_zpow _ hj] at ok
  · exact Or.inl b0

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0,near1] with u d0 d1
      simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hp,hq]
      ring

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.body rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    rcases hq : I.toInt? (env "q") with _|jq
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    have near1 : ∀ᶠ u in 𝓝 (t^2), jq<0 → (env "c"+(env "d"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "c"+(env "d"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0,near1] with u wdom d0 d1
      simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp,hq]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_real_integer_exponents : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.Holds .real := rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_complex_integer_exponents : rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution.Holds .complex := rubi01_01_02_04Rule020XPowerTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.3.4 #5: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.body rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.result
      rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_one_quarter I, false_or] at *
  tauto

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule015XPowerOverProductOfFourthRootOfQuadraticBinomialAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.3.4 #8: rewriting as the same integral. -/
theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.conditions
      rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.body rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.result
      rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  simp only [Toolkit.not_exists_toInt_three_quarters I, false_or] at *
  tauto

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_real : rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_complex : rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule018XPowerOverProductOfQuadraticBinomialToThreeFourthsAndQuadraticBinomialUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_01_02_04Rule002XCubedTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule003XPowerTimesTwoQuadraticBinomialPowersClosedForm _root_.OSR.Rubi.rubi01_01_02_04Rule022XPowerTimesQuadraticBinomialPowerTimesQuadraticBinomialClosedForm
  _root_.OSR.Rubi.rubi01_01_02_04Rule011TwoXPowersTimesQuadraticBinomialPowerSubstitution _root_.OSR.Toolkit.bNonzeroOrMOneCondition
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- #19: the substitution `u = x^2`. -/
theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.conditions rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.body
      rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.result rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.integrals rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hA, hC⟩ := hF
  refine ⟨⟨K.defined_affine_nhds hA.self_of_nhds, K.defined_affine_nhds hC.self_of_nhds⟩,
    fun Φ h1 => ?_⟩
  have h2 : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert (h1.comp t h2).const_mul 2⁻¹ using 1
  · rfl
  field_simp

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_real : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_complex : rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_04Rule019XTimesTwoQuadraticBinomialPowersSubstitution_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

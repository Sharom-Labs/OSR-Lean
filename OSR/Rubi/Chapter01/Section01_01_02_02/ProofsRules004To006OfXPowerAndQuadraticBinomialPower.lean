module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.body
      rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  refine ⟨⟨by rw [hk']; exact K.defined_intCast_nhds_of_ne_zero hT2 k, K.defined_affine_nhds hA0⟩, fun Φ h1 => ?_⟩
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
  generalize (t * t) ^ k = Z, P.pow (a + b * P.pow t 2) p = A
  field_simp

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_real : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_complex : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.conditions rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.body rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.result rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.integrals rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_real_integer_exponents : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.Holds .real := rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution.Holds .complex := rubi01_01_02_02Rule004XPowerTimesQuadraticBinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.2 #6: rewriting as the same integral. -/
theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.conditions
      rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.body rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.result
      rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_real : rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_complex : rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule005XPowerTimesQuadraticBinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1122r7` with the condition `a ≠ 0`. -/
def rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction with
    id := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.int (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .gt (.int 0) (.app2 .add (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 1)),
    .ne (.var "m") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.2 #7: raising `m` by 2. -/
def rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions : CalculusRule := { rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate with
  id := "integration.rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:7"
  conditions := [.ne (.var "m") (.int (-1)),
    .ne (.var "a") (.int 0)] }

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.conditions
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.body
        rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.result
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => v) hd2.self_of_nhds (hasDerivAt_id' t)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 1) = P.pow t m * t ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2) p = W2 at *
  generalize P.pow t (m + 1) = W3 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  generalize hz2 : a + b * t ^ 2 = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.conditions
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.body
        rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.result
      rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.integrals :=
  ReductionHoldsForAllExponents.of_implied_conditions
    (ConditionsImply.of_subset (by simp [List.Subset, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions]))
    (rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws I P K)

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_real : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_complex : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionDenominatorConditions_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_complex : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction_holds_complex : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction_holds_real : rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReduction, rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate]) (by simp)
    rubi01_01_02_02Rule006XPowerTimesQuadraticBinomialPowerReductionNondegenerate_holds_real.off_all_cuts_real

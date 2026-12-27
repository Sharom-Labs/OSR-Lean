module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.body
      rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "p" = p at *
  obtain ⟨k, hk⟩ := hcs
  obtain ⟨hX, hA⟩ := hF
  have hk' := (I.toInt?_eq _ _).1 hk
  have hT := K.ne_zero _ _ hX.self_of_nhds
  have hT2 : P.pow t 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 hT
  have hA0 := hA.self_of_nhds
  have h4 : P.pow t 4 = P.pow (P.pow t 2) 2 := by
    have := K.pow_int t 4
    simp only [Int.cast_ofNat, zpow_ofNat] at this
    rw [this, K.pow_two, K.pow_two]; ring
  have hcont : Continuous fun w => a + b * w + c * P.pow w 2 := by
    simp only [K.pow_two]; fun_prop
  rw [h4] at hA0
  refine ⟨⟨by rw [hk']; exact K.defined_intCast_nhds_of_ne_zero hT2 k,
    (hcont.tendsto (P.pow t 2)).eventually (K.defined_nhds _ _ hA0)⟩, fun Φ h1 => ?_⟩
  have hsq : HasDerivAt (fun v => P.pow v 2) (2 * t) t := by
    have h : (fun v => P.pow v 2) = fun v => v ^ 2 := funext fun v => K.pow_two v
    rw [h]; simpa using hasDerivAt_pow 2 t
  convert ((h1.comp t hsq).const_mul (P.pow 2 (-1))) using 1
  · rfl
  have hk2 := hk'
  rw [K.pow_neg_one] at hk2
  have hm : m = ((2 * k + 1 : ℤ) : 𝕜) := by push_cast; linear_combination 2 * hk2
  rw [h4, hk', hm, K.pow_int, K.pow_int, K.pow_neg_one, zpow_add₀ hT, zpow_one, zpow_mul, zpow_two]
  generalize P.pow (a + b * P.pow t 2 + c * P.pow (P.pow t 2) 2) p = A
  rw [K.pow_two]
  field_simp

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_off_all_cuts : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.HoldsOffAllCuts .complex :=
  rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_off_all_cuts

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic
local syntax "simplifyExpr" simpArgs (location)? : tactic
macro_rules
  | `(tactic| simplifyExpr [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.substs := by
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
      simplifyExpr [rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hp] at h
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [near0] with u d0
      simplifyExpr [rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hp]
      ring

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_02Rule014XTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents (I : FieldInterpretation K) : SubstitutionHolds I "x" rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.conditions rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.body rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.result rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.integrals rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.substs := by
  apply Toolkit.substitution_holds_for_square
  · intro env Φ z
    simp [Defined,eval]
  · intro env guards t source
    have i2 : I.toInt? (2:K)=some 2 := (I.toInt?_eq _ _).2 (by norm_num)
    have i4 : I.toInt? (4:K)=some 4 := (I.toInt?_eq _ _).2 (by norm_num)
    have im : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
    have sq (z:K) : (z^2)^2=z^4 := by ring
    obtain ⟨j,val,half⟩ := Toolkit.exists_odd_of_half_pred_isInteger I env (guards (.int Toolkit.halfOfMMinusOne) (by simp [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Toolkit.halfOfMMinusOne]))
    have hm : I.toInt? (env "m")=some (2*j+1) := (I.toInt?_eq _ _).2 val
    rcases hp : I.toInt? (env "p") with _|jp
    · have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
    have avoid : 2*j+1<0 → t≠0 := by
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h
      tauto
    have nearW : ∀ᶠ u in 𝓝 (t^2), j<0 → (u:K)≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun z:K=>z) continuousAt_id
      intro hj
      exact pow_ne_zero _ (avoid (by omega))
    have near0 : ∀ᶠ u in 𝓝 (t^2), jp<0 → (env "a"+(env "b"*u)+(env "c"*(u^2)))≠0 := by
      apply Toolkit.eventually_ne_zero_of_condition (a:=fun u:K=>(env "a"+(env "b"*u)+(env "c"*(u^2)))) (by fun_prop)
      have h := source.self_of_nhds
      simplifyExpr [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp] at h ⊢
      tauto
    refine ⟨?_,?_,?_⟩
    · filter_upwards [nearW,near0] with u wdom d0
      simplifyExpr [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      tauto
    · norm_num [Defined,eval,im]
    · simplifyExpr [rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution,Defined,eval,i2,i4,im,sq,hm,half,hp]
      rw [← Toolkit.sq_zpow_mul_self j t avoid]
      ring

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.Holds .real := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #15: rewriting as the same integral. -/
theorem rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.conditions
      rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.body rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.result
      rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_real : rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

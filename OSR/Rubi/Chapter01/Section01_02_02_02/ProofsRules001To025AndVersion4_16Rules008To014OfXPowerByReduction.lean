module

public import OSR.FractionalPower.Functions
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.TrinomialProducts
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01.Lemmas
import OSR.Rubi.Chapter01.Section01_02_02_02.Lemmas
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsUnreleasedRules024To027AndVersion4_16Rules009To015
import OSR.Toolkit.General
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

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

theorem rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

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
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction with non-degeneracy conditions (numerically checked) -/
def rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:16"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p")))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.app2 .add (.var "p") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 1)) (.pow (.app2 .mul (.app2 .mul (.var "a") (.pow (.var "d") (.int 2))) (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.int 2))) (.app2 .add (.app2 .mul (.var "b") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 3))) (.app2 .mul (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 5))) (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 4)))) (.var "p"))))]
  independent := ["a", "b", "c", "d", "p", "m"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.int (-1)) (.var "m"),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m")),
    .ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)]
  priority := 18316
  description := "RUBI 1.2.2.2 #16"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:16" "1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p.m#16"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
    rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℝ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℝ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℝ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.real, Toolkit.intValue_real_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval, h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, Toolkit.intValue_real_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      rw [← (intValue?_eq_some_iff _ _).1 hkm]
      simp [Condition.Holds, Defined, eval, FieldInterpretation.real] at h
      linarith
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.real (Function.update env "x" w) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" * t)) ^ (m + 2) *
        ((env "b" * ((env "m" + (2 * env "p")) + 3)) +
        ((env "c" * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.real, hkk, emm2, Toolkit.intValue_real_two, ivl4, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.real (assignmentWithIntegralValues env (rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result) =
            fun w => ((((env "d" * w)) ^ (m + 1) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "d") * (env "m" + 1)))⁻¹) +
            ((-1) * (((env "a" * (env "d") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.real, emm1, emk1, Toolkit.intValue_real_neg_one, Toolkit.intValue_real_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.real (Function.update env "x" t) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body =
        ((env "d" * t)) ^ (m) * (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) :=
        by
      simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, eval, FieldInterpretation.real, hkm, hkk, Toolkit.intValue_real_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "d") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℝ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

set_option maxHeartbeats 1000000 in
theorem rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
    rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals
  intro env hc t hF
  have ivl3 : intValue? (3 : ℂ) = some (3) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl4 : intValue? (4 : ℂ) = some (4) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have ivl5 : intValue? (5 : ℂ) = some (5) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hn0 : (env "b") ^ 2 + (((-4) * env "a") * env "c") ≠ 0 := by
    simpa [Condition.Holds, Defined, eval, FieldInterpretation.complex, Toolkit.intValue_complex_two, ivl3, ivl4,
        ivl5] using hc (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
  have hc4 :=
      hc (.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
  have hn4_0 : env "a" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  have hn4_1 : env "d" ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  have hn4_2 : env "m" + 1 ≠ 0 :=
      by intro h0; simp [Condition.Holds, Defined, eval,
      h0] at hc4
  rcases hkm : intValue? (env "m") with _ | m
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, Toolkit.intValue_complex_two, ivl4] at h
  rcases hkk : intValue? (env "p") with _ | k
  · exfalso
    have h := hF.self_of_nhds
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h
  have hb1 : m < -1 := by
    have h := hc (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate])
    simp [Condition.Holds, Defined, eval, FieldInterpretation.complex, (intValue?_eq_some_iff _ _).1 hkm, Complex.ext_iff] at h
    have h' : ((m : ℤ) : ℝ) < (-1 : ℝ) := by
      exact_mod_cast h
    exact_mod_cast h'
  have hltm : m < 1 → m < 0 := by omega
  have emm1 : intValue? (env "m" + 1) = some (m + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emm2 : intValue? (env "m" + 2) = some (m + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm1 : intValue? (env "m" + -1) = some (m - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have emmm2 : intValue? (env "m" + -2) = some (m - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkm]; push_cast; ring)
  have hom1 : m + 1 < 0 → m < 0 := by omega
  have hom2 : m + 2 < 0 → m < 0 := by omega
  have emk1 : intValue? (env "p" + 1) = some (k + 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emk2 : intValue? (env "p" + 2) = some (k + 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk1 : intValue? (env "p" + -1) = some (k - 1) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have emmk2 : intValue? (env "p" + -2) = some (k - 2) :=
    (intValue?_eq_some_iff _ _).2 (by rw [(intValue?_eq_some_iff _ _).1 hkk]; push_cast; ring)
  have hok1 : k + 1 < 0 → k < 0 := by omega
  have hok2 : k + 2 < 0 → k < 0 := by omega
  have hD : ∀ w, Defined FieldInterpretation.complex (Function.update env "x" w) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body →
      (m < 0 → (env "d" * w) ≠ 0) ∧
          (k < 0 → ((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4)) ≠ 0) := by
    intro w h
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h := hD w hw
    simp [Defined, eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4] at h ⊢
    try tauto
  · filter_upwards [hF] with w hw
    have h := hD w hw
    simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two,
        ivl4] at h hn0 hn4_0 hn4_1 hn4_2 ⊢
    try tauto
  · simp only [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hΦ' : HasDerivAt (Φ "I1") ((((env "d" * t)) ^ (m + 2) *
        ((env "b" * ((env "m" + (2 * env "p")) + 3)) +
        ((env "c" * ((env "m" + (4 * env "p")) + 5)) * (t) ^ 2))) *
        (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k)) t := by
      convert hΦ using 1
      simp [eval, FieldInterpretation.complex, hkk, emm2, Toolkit.intValue_complex_two, ivl4, -mul_eq_mul_left_iff,
          -mul_eq_mul_right_iff]
    have hfun : (fun w => eval FieldInterpretation.complex (assignmentWithIntegralValues env (rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals.map (·.1)) Φ
        "x" w) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result) =
            fun w => ((((env "d" * w)) ^ (m + 1) *
            (((env "a" + (env "b" * (w) ^ 2)) + (env "c" * (w) ^ 4))) ^ (k + 1)) *
            (((env "a" * env "d") * (env "m" + 1)))⁻¹) +
            ((-1) * (((env "a" * (env "d") ^ 2) * (env "m" + 1)))⁻¹) * Φ "I1" w := by
      funext w
      simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, eval, assignmentWithIntegralValues, FieldInterpretation.complex, emm1, emk1, Toolkit.intValue_complex_neg_one, Toolkit.intValue_complex_two, ivl4,
          -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
    have hEF : eval FieldInterpretation.complex (Function.update env "x" t) rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body =
        ((env "d" * t)) ^ (m) * (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k) :=
        by
      simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate, eval, FieldInterpretation.complex, hkm, hkk, Toolkit.intValue_complex_two, ivl4]
    rw [hfun, hEF]
    obtain ⟨hBm0, hBk0⟩ := hD t hF.self_of_nhds
    have hdzm : ∀ E : ℤ, (E < 0 → m < 0) → (env "d" * t) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBm0 (hEm (by omega)))
    have hdzk : ∀ E : ℤ, (E < 0 → k < 0) →
        ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ E := by
      intro E hEm
      by_cases hE : 0 ≤ E
      · exact Or.inr hE
      · exact Or.inl (hBk0 (hEm (by omega)))
    refine ((((HasDerivAt.comp t (hasDerivAt_zpow (m +
        1) _ (hdzm (m +
        1) (by omega))) ((hasDerivAt_const t (env "d")).mul (hasDerivAt_id' t))).mul (HasDerivAt.comp t (hasDerivAt_zpow (k + 1) _ (hdzk (k + 1) (by omega))) (((hasDerivAt_const t (env "a")).add ((hasDerivAt_const t (env "b")).mul ((hasDerivAt_id' t).pow 2))).add ((hasDerivAt_const t (env "c")).mul ((hasDerivAt_id' t).pow 4))))).mul (hasDerivAt_const t ((((env "a" * env "d") * (env "m" + 1)))⁻¹))).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, add_sub_cancel_right]
    have hn4_2c : ((m : ℤ) : ℂ) + 1 ≠ 0 := by rw [← (intValue?_eq_some_iff _ _).1 hkm]; exact hn4_2
    rw [(intValue?_eq_some_iff _ _).1 hkm] at *
    rw [(intValue?_eq_some_iff _ _).1 hkk] at *
    push_cast
    rcases eq_or_ne m 0 with hm0 | hm0
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hm0
        exact absurd hb1 (by omega)
      · subst hm0
        exact absurd hb1 (by omega)
    · rcases eq_or_ne k 0 with hk0 | hk0
      · subst hk0
        simp only [zero_add, zpow_zero, zpow_one, Int.cast_zero, zero_mul, mul_zero,
            add_zero]
        have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        field_simp
        ring
      · have hdmm : (env "d" * t) ≠ 0 ∨ 0 ≤ m - 1 := by
          by_cases hm : m < 0
          · exact Or.inl (hBm0 hm)
          · exact Or.inr (by omega)
        have e0m : ((env "d" * t)) ^ m = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 1 hdmm
          rwa [show m - 1 + ((1 : ℕ) : ℤ) = m by push_cast; ring] at this
        have e1m : ((env "d" * t)) ^ (m + 1) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 2 hdmm
          rwa [show m - 1 + ((2 : ℕ) : ℤ) = m + 1 by push_cast; ring] at this
        have e2m : ((env "d" * t)) ^ (m + 2) = ((env "d" * t)) ^ (m - 1) * ((env "d" * t)) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg ((env "d" * t)) (m - 1) 3 hdmm
          rwa [show m - 1 + ((3 : ℕ) : ℤ) = m + 2 by push_cast; ring] at this
        simp only [e0m, e1m, e2m]
        have hdmk : ((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4)) ≠ 0 ∨ 0 ≤ k - 1 := by
          by_cases hm : k < 0
          · exact Or.inl (hBk0 hm)
          · exact Or.inr (by omega)
        have e0k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ k =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 1 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 1 hdmk
          rwa [show k - 1 + ((1 : ℕ) : ℤ) = k by push_cast; ring] at this
        have e1k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 1) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 2 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 2 hdmk
          rwa [show k - 1 + ((2 : ℕ) : ℤ) = k + 1 by push_cast; ring] at this
        have e2k : (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k + 2) =
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) *
            (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ 3 := by
          have := zpow_add_natCast_of_ne_zero_or_nonneg (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) (k - 1) 3 hdmk
          rwa [show k - 1 + ((3 : ℕ) : ℤ) = k + 2 by push_cast; ring] at this
        simp only [e0k, e1k]
        generalize ((env "d" * t)) ^ (m - 1) = Pm
        generalize (((env "a" + (env "b" * (t) ^ 2)) + (env "c" * (t) ^ 4))) ^ (k - 1) = Pk
        field_simp
        ring

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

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

/-- 1.2.2.2 #r1222c1: taking `x^2` out of the binomial. -/
theorem rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_real : rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting.HoldsForAllExponents .real := by
  show rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.HoldsForAllExponents .real
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.conditions
    rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.body rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.result
      rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.integrals
  intro env hcs t hF
  simp [rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_neg_one, K.pow_two] at *
  simp only [Toolkit.real_pow_four, Toolkit.real_pow_defined_iff] at *
  obtain ⟨h1, h2⟩ := hF
  obtain ⟨k, hk⟩ := hcs
  obtain rfl := (FieldInterpretation.real.toInt?_eq _ _).1 hk
  have hf : ∀ x : ℝ, b * x ^ 2 + c * x ^ 4 = x ^ 2 * (b + c * x ^ 2) := fun x => by ring
  have hdx := h1.mono fun x h => mul_ne_zero_iff.1 (Toolkit.base_ne_zero_of_pow_defined h)
  have d0 := hdx.self_of_nhds.1
  have hn : ∀ᶠ x in 𝓝 t, b + c * x ^ 2 ≠ 0 := h2.mono fun x h =>
    right_ne_zero_of_mul (by rw [← hf]; exact Toolkit.base_ne_zero_of_pow_defined h)
  refine ⟨⟨h1.mono fun x h => ?_, hn.mono fun x h => Or.inr ⟨h, k, rfl⟩⟩, fun Φ i =>
    ⟨⟨Or.inr ⟨d0, 2 * k, by push_cast; ring⟩, Or.inl ?_⟩, (i.const_mul _).congr_deriv ?_⟩⟩
  · simpa using Section01_02_02_02.pow_defined_add_int (2 * k) h
  · exact Section01.real_pow_ne_zero_of_defined (Or.inr ⟨d0, 2 * k, by push_cast; ring⟩)
  have e2 : PowerExtension.real.pow (d * t) (m + 2 * k) = PowerExtension.real.pow (d * t) m * (d * t) ^ (2 * k)
    :=
    PowerDerivativeLaws.real.pow_eq_pow_mul_zpow (2 * k) (Toolkit.base_ne_zero_of_pow_defined h1.self_of_nhds) (by push_cast; ring)
  have e3 : PowerExtension.real.pow d (2 * k) = d ^ (2 * k) := by
    have := Section01.real_pow_intCast_eq_zpow d (2 * k)
    push_cast at this
    exact this
  have t0 := hdx.self_of_nhds.2
  rw [e2, e3, Section01.real_pow_intCast_eq_zpow, Section01.real_pow_intCast_eq_zpow, hf, mul_zpow, mul_zpow, ← zpow_natCast t 2, ← zpow_mul]
  have := zpow_ne_zero (2 * k) d0
  field_simp
  push_cast
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #7: raising `m` by 4 and lowering `p` by 1. -/
theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.conditions
      rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.body rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.result
      rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, ho2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have ho21n := oc.ne _ _ (oc.trans _ _ _ ho2 ho1)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 4) :=
    hba.mono fun x h => K.defined_of_eq_add_int (4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 2 * p + 1 = 0 := by grind
  have hg3 : ¬(d) ^ 4 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 4) = P.pow (d * t) m * (d * t) ^ 4 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 4 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 4) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule007XPowerTimesQuarticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

/-- 1.2.2.2 #8: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.conditions
      rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.body rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.result
      rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (b * t ^ 2 + c * t ^ 4) p /
    (b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule008XPowerTimesQuarticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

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

theorem rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_complex : rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule015XPowerTimesQuarticTrinomialPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.2.2.2 #19: raising `m` by 2 and lowering `p` by 1. -/
theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.conditions
      rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.result
      rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬m + 1 = 0 := by grind
  have hg3 : ¬d ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul (K.hasDerivAt_comp_div
    (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule019XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.2.2 #21: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.conditions
      rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.body rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.result
      rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hl2, -, hi1, -⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real := by
  show rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.HoldsForAllExponents .real
  exact rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex := by
  show rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy.HoldsForAllExponents .complex
  exact rubi01_02_02_02Rule021XPowerTimesQuarticTrinomialPowerReductionCopy_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

/-- 1.2.2.2 #22: lowering `m` by 4 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.conditions
      rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.body rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.result
      rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, ho1, hi1, -⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule022XPowerTimesQuarticTrinomialPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c18` with the conditions `c ≠ 0`, `m + 4 p + 1 ≠ 0` and `m + 4 p - 1 ≠ 0`. -/
def rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionCopy with
    id := "integration.rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate"
    conditions := rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionCopy.conditions ++ [.ne (.var "c") (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0), .ne (.app2
      .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.app2 .mul (.int (-1)) (.int
      1))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #18: lowering `m` by 2 and `p` by 1. -/
theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hl1, hi1, -, hn2, hn3, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hbb.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).fun_mul
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = P.pow (a + b * t ^ 2 + c * t ^ 4) p /
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 p (p + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  generalize hw3 : m + 4 * p + -1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz2
  grind

theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule018XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c23` with the condition `a ≠ 0`. -/
def rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy with
    id := "integration.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate"
    conditions := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy.conditions ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #23: raising `p` by 1. -/
theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, hl1, hi1, -, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).fun_mul ((((hasDerivAt_id' t).fun_pow 2).const_mul
    _).const_add _)).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4)
    hd1.self_of_nhds (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + 1) = P.pow (d * t) m * (d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + 1) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c24` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction with
    id := rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .gt (.var "m") (.int 3),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "p")),
    .or (.int (.var "p")) (.int (.var "m"))] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #24: lowering `m` by 4. -/
theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.body
        rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.result
      rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, ho1, hn2, hi1, -, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    (((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : m + 4 * p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  grind

theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1222c3` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .gt (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #3: lowering `m` by 2. -/
theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1222c4` with the conditions `b ≠ 0` and `p + 1 ≠ 0`. -/
def rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm with
    id := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)] ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.var "p") (.int 1)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #4: closed form. -/
theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.conditions
      rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.body
        rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.result := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, he1, hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 hp1 hp2
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) m = W4 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_real : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_complex : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1222c5` with the condition `b ≠ 0`. -/
def rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .int (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.pow (.int 2) (.int (-1)))),
    .gt (.int 0) (.app2 .mul (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.pow (.int 2) (.int (-1)))),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #5: raising `m` by 2. -/
theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, -, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬d ^ 2 = 0 := by grind
  have hg2 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1222c9` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 2)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #9: lowering `m` by 4 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-4)) = P.pow (d * t) m / (d * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-4)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c10` with the condition `b ≠ 0`. -/
def rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #10: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1222c11` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #11: lowering `m` by 2. -/
theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1222c12` with the condition `b ≠ 0`. -/
def rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #12: raising `m` by 2. -/
theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 2 * p + 1 = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  have hg3 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  :=
  rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction) rfl []
    (by simp [rubi01_02_02_02Rule020XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction]) (by simp)
    rubi01_02_02_02Version4_16Rule011XPowerTimesQuarticTrinomialPowerReduction_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule024XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule003XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule003XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm_holds_complex : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm_holds_real : rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate) rfl [(.ne (.app2 .add (.var "p") (.int 1)) (.int 0))]
    (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm, rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate]) (by
      intro env h
      have h0 := h (.nint (.var "p")) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      have h1 := h (.eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 3)) (.int 0)) (by simp [rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedForm])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_02Rule004XPowerTimesQuarticPowerClosedFormNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule005XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule005XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule009XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule009XPowerTimesQuarticPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction_holds_complex : rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction_holds_real : rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule014XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate, rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionCopy]) (by simp)
    rubi01_02_02_02Rule023XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real

theorem OSR.Rubi.rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_complex_integer_exponents : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction_holds_real_integer_exponents : rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate) rfl [(.ne (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.app2 .add (.var "m") (.int 1))) (.int 0))]
    (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction, rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h1 := h (.gt (.int (-1)) (.var "m")) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h2 := h (.or (.int (.var "p")) (.int (.var "m"))) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      have h4 := h (.ne (.var "a") (.int 0)) (by simp [rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_02_02Rule025XPowerTimesQuarticTrinomialPowerReductionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents : rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex : rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .complex :=
  Calculus.CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution_holds_real : rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution.HoldsForAllExponents .real :=
  Calculus.CalculusRule.HoldsForAllExponents.real_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real

theorem OSR.Rubi.rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents : rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution) rfl []
    (by simp [rubi01_02_02_02Version4_16Rule008XPowerTimesQuarticTrinomialPowerSubstitution, rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution]) (by simp)
    rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real_integer_exponents

module

public import OSR.Calculus
public import OSR.Rubi.Chapter01.Section01_03_01Version4_16.StatedVersion4_16Rule001
import Mathlib.Data.String.Basic
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.1List: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_03_01Version4_16Rule001CubicPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1"
  shape := .antiderivSubst; x := "x"
  body := (.pow (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))) (.var "p"))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.pow (.int 3) (.var "p")) (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.pow (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 3) (.var "a")) (.var "c")) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.pow (.var "c") (.int (-1)))) (.app2 .mul (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 3))) (.pow (.var "b") (.int (-1))))) (.var "p")))]
  substs := [("I1", (.app2 .add (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 3) (.var "d")) (.int (-1)))) (.var "x")))]
  independent := ["a", "b", "c", "d", "p"]
  conditions := [.int (.var "p"),
    .gt (.var "p") (.int 0),
    .eq (.app2 .add (.pow (.var "c") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.var "d"))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 19009
  description := "RUBI 1.3.1 #1"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p:1" "1 Algebraic functions/1.3 Miscellaneous/1.3.1 P(x)^p.m#1"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

private theorem cubic_shift_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    (I : FieldInterpretation 𝕜) (hlt : ∀ n : ℤ, I.lt 0 (n : 𝕜) ↔ 0 < n) :
    SubstitutionHolds I "x" rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.body
      rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.result rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.integrals rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.substs := by
  apply substitution_holds_with_constant_factor rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.body (rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : I.toInt? (-1:𝕜) = some (-1) := (I.toInt?_eq _ _).mpr (by norm_num)
  have i2 : I.toInt? (2:𝕜) = some (2) := (I.toInt?_eq _ _).mpr (by norm_num)
  have i3 : I.toInt? (3:𝕜) = some (3) := (I.toInt?_eq _ _).mpr (by norm_num)
  rcases hp : I.toInt? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Defined,eval, hp, i2,i3,im] at h
  have g1 := hc _ (show rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions[1]! ∈ rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions by simp [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate])
  rnorm [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,im,i2,i3,hp] at g1
  have g2 := hc _ (show rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions by simp [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate])
  rnorm [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,im,i2,i3,hp] at g2
  have g3 := hc _ (show rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions[3]! ∈ rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.conditions by simp [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate])
  rnorm [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,im,i2,i3,hp] at g3
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,im,i2,i3,hp] at hPoint hF ⊢
  have ib : env "b" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have id : env "d" ≠ 0 := by
    intro hz
    simp [hz,g3] at g2
  have eP := (I.toInt?_eq _ _).mp hp
  have pPos : 0 < p := by rw [eP] at g1; exact (hlt p).1 g1
  let U (v : 𝕜) := env "c"*((env "d")⁻¹*(1/3))+v
  let P (v : 𝕜) := env "a"+env "b"*v+env "c"*v^2+env "d"*v^3
  let H (u : 𝕜) := (3*env "a"*env "c"+ -env "b"^2)*(env "c")⁻¹ + env "c"^2*u^3*(env "b")⁻¹
  have identity : H (U t) = 3*P t := by
    dsimp [U,P,H]
    field_simp [ib,id,g3]
    clear * - g2
    grobner
  have derivative : HasDerivAt U 1 t := by
    simpa [U] using (hasDerivAt_id' t).const_add (env "c"*((env "d")⁻¹*(1/3)))
  have hz : (3:𝕜)^p ≠ 0 := zpow_ne_zero _ (by norm_num)
  refine ⟨hz,id,⟨⟨g3,ib⟩,by intro hp; omega⟩,1,?_,?_⟩
  · exact derivative
  · change P t^p = (3^p)⁻¹ * H (U t)^p * 1
    rw [identity,mul_zpow]
    field_simp


theorem rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.Holds .real :=
  cubic_shift_holds .real (fun n => by change (0 : ℝ) < (n : ℝ) ↔ 0 < n; exact_mod_cast Iff.rfl)

theorem rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate.Holds .complex :=
  cubic_shift_holds .complex (fun n => by simp [FieldInterpretation.complex])

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitution_holds_real_integer_exponents : rubi01_03_01Version4_16Rule001CubicPowerSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_03_01Version4_16Rule001CubicPowerSubstitution, rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate]) (by simp)
    rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_03_01Version4_16Rule001CubicPowerSubstitution_holds_complex_integer_exponents : rubi01_03_01Version4_16Rule001CubicPowerSubstitution.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate) rfl []
    (by simp [rubi01_03_01Version4_16Rule001CubicPowerSubstitution, rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate]) (by simp)
    rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate_holds_complex_integer_exponents

namespace OSR.Rubi

open OSR OSR.Calculus Filter Topology

/-- For `a=1`, `b=c=3`, `d=1`, `p=2`, both cubic-shift records apply at zero. -/
theorem rubi01_03_01Version4_16Rule001CubicPowerSubstitution_applies_complex :
    let r := rubi01_03_01Version4_16Rule001CubicPowerSubstitution
    let s := rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate
    ∃ env : String → ℂ,
      (∀ c ∈ r.conditions, c.Holds .complex env) ∧ (∀ c ∈ s.conditions, c.Holds .complex env) ∧
      (∀ᶠ z in 𝓝 (0 : ℂ), Defined .complex (Function.update env "x" z) r.body ∧
        Defined .complex (Function.update env "x" z) s.body) ∧ eval .complex env r.body = 1 := by
  let env (n : String) : ℂ := if n = "b" ∨ n = "c" then 3 else if n = "p" then 2 else if n = "x" then 0 else 1
  have i2 : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i3 : intValue? (3 : ℂ) = some 3 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i : FieldInterpretation.complex.toInt? 2 = some 2 := i2
  have j : FieldInterpretation.complex.toInt? 3 = some 3 := i3
  refine ⟨env, ?_, ?_, Filter.Eventually.of_forall fun z => ?_, ?_⟩ <;>
    norm_num [env, rubi01_03_01Version4_16Rule001CubicPowerSubstitution,
      rubi01_03_01Version4_16Rule001CubicPowerSubstitutionNondegenerate,
      Condition.Holds, Defined, eval, i, j, FieldInterpretation.complex, i2, i3]

end OSR.Rubi

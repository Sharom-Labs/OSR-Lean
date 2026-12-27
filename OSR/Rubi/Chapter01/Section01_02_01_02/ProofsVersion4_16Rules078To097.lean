module

public import OSR.Rubi.Chapter01.Section01_02_01_02.ProofsLinearOverSqrtQuadraticSubstitutionComplex -- shake: keep (export reads the proof through this layout module)
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Rubi.Chapter01.Section01_02_01.Lemmas
import OSR.Rubi.Chapter01.Section01_02_01_02.Lemmas
import OSR.Toolkit.ChainRuleSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.SummandsAndFactors

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

attribute [local simp] _root_.OSR.Toolkit.intValue_real_two _root_.OSR.Toolkit.intValue_real_one _root_.OSR.Toolkit.intValue_real_neg_one _root_.OSR.Toolkit.intValue_real_four _root_.OSR.Toolkit.intValue_complex_neg_one
open OSR OSR.Calculus Filter Topology

open Lean.Parser.Tactic

local syntax "normalise" simpArgs (location)? : tactic
macro_rules
  | `(tactic| normalise [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.Holds .real := by
  apply Toolkit.substitutionHolds_of_chain_rule rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.body (rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.integrals[0]!).2 (rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.substs[0]!).2 (Toolkit.leftFactorOrSelf rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.result) (by decide) (by decide)
  intro env guards t source
  have g0 := guards _ (show rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions[0]! ∈ rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions by simp [rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution])
  have g1 := guards _ (show rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions[1]! ∈ rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution.conditions by simp [rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution])
  normalise [rubi01_02_01_02Version4_16Rule097OneOverProductOfLinearAndSqrtQuadraticSubstitution,Toolkit.leftFactorOrSelf,Condition.Holds,Defined,eval,FieldInterpretation.real] at g0 g1 source ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let Q (x:ℝ) := a+b*x+c*x^2
  let L := d+e*t
  let B := b*e + -(2*c*d)
  let N (x:ℝ) := 2*a*e+ -(b*d)+B*x
  let P := 4*c*d^2-4*b*d*e+4*a*e^2
  have pq : 0 < Q t := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm source.2.2.self_of_nhds))
  have ln : L≠0 := source.2.1.self_of_nhds
  have discr : P*Q t-(N t)^2 = L^2*(4*a*c-b^2) := by dsimp [P,Q,N,B,L]; ring
  have dg : 4*a*c-b^2≠0 := by
    intro z; apply g0
    dsimp [a,b,c] at z
    linear_combination -z
  have dn := Toolkit.hasDerivAt_real_linear (2*a*e+ -(b*d)) B t
  have dq := Section01_02_01.hasDerivAt_quadratic_polynomial a b c t
  have D := Section01_02_01.hasDerivAt_div_sqrt_substitution (Q:=Q) (N:=N) (l:=L) (p:=P) (k:=-2) dq dn pq ln
    (discr ▸ mul_ne_zero (pow_ne_zero _ ln) dg) (by dsimp [P,Q,N,B,L]; ring)
  obtain ⟨near,v,hd,eqv⟩ := D
  refine ⟨?_,?_,v,?_,?_⟩
  · exact ⟨source.1,source.2.2⟩
  · simpa only [P,N,B,Q,a,b,c,d,e,sub_eq_add_neg] using near
  · exact hd
  · simpa only [N,B,Q,a,b,c,d,e,P,L,sub_eq_add_neg,mul_inv_rev,neg_mul] using eqv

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

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.conditions rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.body rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.result
      rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.cTimesDSquaredPlusATimesESquared (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  · simp only [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.Holds .real := rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion.Holds .complex := rubi01_02_01_02Version4_16Rule079OneOverProductOfLinearAndQuadraticBinomialExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

theorem rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws_integer_exponents (I : FieldInterpretation 𝕜) :
    ReductionHolds I "x" rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.conditions rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.body rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.result
      rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.integrals := by
  intro env hc t hF
  have hK := hc (.ne Toolkit.cTimesDSquaredMinusBTimesDTimesEPlusATimesESquared (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion])
  simp [Condition.Holds, Defined, eval, Toolkit.toInt_two] at hK
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;>
    · filter_upwards [hF] with w hw
      simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at hw ⊢
      tauto
  · exact Eventually.of_forall fun _ => by
      simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, Defined, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two, hK]
  · simp only [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hΦ
    obtain ⟨h1, h2⟩ := hΦ
    have ht := hF.self_of_nhds
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, Defined, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two] at ht
    obtain ⟨hA, hB⟩ := ht
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.integrals.map (·.1)) Φ "x" w)
        rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.result) = fun w => env "e" ^ 2 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I1" w + 1 * (env "c" * env "d" ^ 2 + -1 * env "b" * env "d" * env "e" + env "a" * env "e" ^ 2)⁻¹ * Φ "I2" w := by
      funext w
      simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, eval, assignmentWithIntegralValues, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    rw [hfun]
    refine ((h1.const_mul _).add (h2.const_mul _)).congr_deriv ?_
    simp [rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion, eval, Toolkit.toInt_neg_one, Toolkit.toInt_two]
    field_simp
    rw [div_eq_one_iff_eq (fun h => hK (by linear_combination h))]
    ring

theorem rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.Holds .real := rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws_integer_exponents FieldInterpretation.real

theorem rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion.Holds .complex := rubi01_02_01_02Version4_16Rule078OneOverProductOfLinearAndQuadraticExpansion_holds_of_laws_integer_exponents FieldInterpretation.complex

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- 1.2.1.2 #87: `√(b x + c x²) = √(b x) √(1 + c x / b)` where `c < 0` and the left side is
positive. -/
theorem rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting_holds_real : rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .real := by
  have K := PowerDerivativeLaws.real
  change ReductionHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x" rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.conditions
    rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.body rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.result
      rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting.integrals
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule087LinearPowerOverSqrtQuadraticRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at *
  simp only [K.pow_neg_one, K.pow_two, Toolkit.real_pow_eq, Toolkit.real_pow_defined_iff, Toolkit.real_root_two_eq, Toolkit.real_root_defined_two_iff] at *
  have hc : c < 0 := hcs.2.2.2.1
  obtain ⟨hD, hR, hS⟩ := hF
  have hQ : ∀ᶠ x in 𝓝 t, 0 < b * x + c * x ^ 2 := hS.mono fun x h => by
    apply Real.sqrt_ne_zero'.1
    rcases h with h | h | h; exacts [h, h.ne', h.1]
  have hP := hQ.mono fun x h => Section01_02_01_02.quadratic_factors_pos_and_eq_mul hc h
  refine ⟨⟨hD, ⟨hP.mono fun x h => h.2.1.le, Or.inl hP.self_of_nhds.1,
    hP.mono fun x h => h.2.2.1.le⟩, hP.mono fun x h =>
      Or.inl ⟨Real.sqrt_ne_zero'.2 h.2.1, Real.sqrt_ne_zero'.2 h.2.2.1⟩⟩,
    fun Φ i1 => i1.congr_deriv ?_⟩
  obtain ⟨-, hbx, -, e⟩ := hP.self_of_nhds
  rw [e, Real.sqrt_mul hbx.le]

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

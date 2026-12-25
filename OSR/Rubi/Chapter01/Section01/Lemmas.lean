module

public import OSR.Toolkit.Algebraic
public import OSR.Toolkit.Provenance
import Mathlib.Data.String.Basic
import OSR.Toolkit.Statements

@[expose] public section
noncomputable section

/-! # Section 1: numbers that are not integers, points off the branch cut, and records of the source of older rules -/

namespace OSR.Rubi.Section01

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.FractionalPower.ConditionHoldsWithPowers _root_.OSR.FractionalPower.DefinedWithPowers _root_.OSR.FractionalPower.evalWithPowers _root_.OSR.FractionalPower.PowerExtension.real _root_.OSR.FractionalPower.PowerExtension.complex _root_.OSR.FieldInterpretation.real
  _root_.OSR.FieldInterpretation.complex Function.update _root_.OSR.Toolkit.variableTimesPowerMOfF _root_.OSR.Toolkit.xPowerTimesPowerPOfTrinomialInXPowerN
  _root_.OSR.Toolkit.powerPOfTrinomialInXPowerN _root_.OSR.Toolkit.xPower _root_.OSR.Toolkit.mPlusNExpression

theorem not_int_of_int_mul_eq_of_not_dvd {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {x : 𝕜} (q d : ℤ)
    (hx : (d : 𝕜) * x = q) (hd : ¬d ∣ q) : ¬∃ k : ℤ, x = k := by
  rintro ⟨k, rfl⟩
  exact hd ⟨k, by exact_mod_cast hx.symm⟩

theorem neg_one_not_mem_slitPlane : (-1 : ℂ) ∉ Complex.slitPlane := by
  norm_num [Complex.mem_slitPlane_iff]

end

section
open OSR OSR.Calculus Filter Topology

theorem reciprocal_substitution_holds_real (cs : List Condition) (F H : Expr)
    (work : ∀ env : String → ℝ, (∀ g∈cs, g.Holds FieldInterpretation.real env) → ∀ t,
      (∀ᶠ z in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" z) F) →
      (∀ z, Defined FieldInterpretation.real (Function.update env "x" z) F → z≠0) ∧
      (∀ w : ℝ, w≠0 → Defined FieldInterpretation.real (Function.update env "x" w⁻¹) F →
        Defined FieldInterpretation.real (Function.update env "x" w) H ∧
        eval FieldInterpretation.real (Function.update env "x" w) H =
          eval FieldInterpretation.real (Function.update env "x" w⁻¹) F * (w^2)⁻¹)) :
    SubstitutionHolds FieldInterpretation.real "x" cs F Toolkit.negativeIntegralVariable [("I1",H)] [("I1",Toolkit.oneTimesXInverse)] := by
  intro env guards t source
  obtain ⟨avoid,exchange⟩ := work env guards t source
  have t0 := avoid t source.self_of_nhds
  have hn : ∀ᶠ z in 𝓝 t, z≠0 := eventually_ne_nhds t0
  have im : intValue? (-1:ℝ)=some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have st (z:ℝ) : substitutedValueAt FieldInterpretation.real env [("I1",Toolkit.oneTimesXInverse)] "x" "I1" z=z⁻¹ := by simp [substitutedValueAt,eval,FieldInterpretation.real,im]
  have img : Tendsto (fun u:ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    simpa using (continuousAt_inv₀ (inv_ne_zero t0)).tendsto
  refine ⟨?_,?_⟩
  · intro i mem
    simp only [List.mem_singleton] at mem
    subst i
    constructor
    · filter_upwards [hn] with z nz
      intro g eq
      simp only [List.lookup_cons_self,Option.some.injEq] at eq
      subst g
      simp [Defined,eval,FieldInterpretation.real,im,nz]
    · change ∀ᶠ u in 𝓝 (substitutedValueAt FieldInterpretation.real env [("I1",Toolkit.oneTimesXInverse)] "x" "I1" t), Defined FieldInterpretation.real (Function.update env "x" u) H
      rw [st]
      filter_upwards [img.eventually source,eventually_ne_nhds (inv_ne_zero t0)] with u h nz
      exact (exchange u nz h).1
  · intro Φ slope
    have d := slope ("I1",H) (by simp)
    change HasDerivAt (Φ "I1") (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env [("I1",Toolkit.oneTimesXInverse)] "x" "I1" t)) H) (substitutedValueAt FieldInterpretation.real env [("I1",Toolkit.oneTimesXInverse)] "x" "I1" t) at d
    rw [st] at d
    have hi := exchange t⁻¹ (inv_ne_zero t0) (by simpa using source.self_of_nhds)
    rw [hi.2,inv_inv] at d
    have derivative := (d.comp t (hasDerivAt_inv t0)).neg
    refine ⟨Eventually.of_forall (fun _ => by simp [Defined]),?_⟩
    convert derivative using 1
    · funext z
      simp [eval,assignmentWithSubstitutedIntegralValues,st]
    · field_simp

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

def provenanceFromIntegrationRulesAndRubi (legacy rubi : String) : Provenance :=
  { method := .derived,
    sources := [
      { name := Toolkit.integrationRulesRepository, locator := legacy, revision := some Toolkit.integrationRulesRevision, license := some "MIT" },
      { name := "Rubi", locator := rubi, revision := some "4.16.1", license := some "MIT" }] }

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
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_pow_ne_zero_of_defined {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) :
    PowerExtension.real.pow u p ≠ 0 := by
  change u ^ p ≠ 0
  rcases h with h | ⟨h, k, rfl⟩
  · exact (Real.rpow_pos_of_pos h p).ne'
  · rw [Real.rpow_intCast]
    exact zpow_ne_zero k h

theorem real_pow_intCast_eq_zpow (u : ℝ) (k : ℤ) : PowerExtension.real.pow u k = u ^ k := Real.rpow_intCast u k

end

end OSR.Rubi.Section01

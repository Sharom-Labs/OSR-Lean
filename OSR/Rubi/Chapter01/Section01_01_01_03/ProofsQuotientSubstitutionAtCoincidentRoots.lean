module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# Reciprocal residuals in the quotient-of-affines substitution

If the second affine form is twice the first and the third equals the first,
both determinants used in the new denominator vanish. This happens on the full
source neighborhood, not just at the common affine root.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def coincidentQuotientSample {𝕜 : Type} [RCLike 𝕜] (s : String) : 𝕜 :=
  if s = "m" ∨ s = "n" then -1/2 else if s = "c" ∨ s = "d" then 2 else 1

private theorem sample_real : ∀ᶠ x : ℝ in 𝓝 0, (0 < 1 + x) ∧ 0 < 2 + 2*x := by
  have h₁ : ContinuousAt (fun x : ℝ => 1 + x) 0 := by fun_prop
  have h₂ : ContinuousAt (fun x : ℝ => 2 + 2*x) 0 := by fun_prop
  exact (h₁.eventually (lt_mem_nhds (by norm_num))).and (h₂.eventually (lt_mem_nhds (by norm_num)))

private theorem sample_complex : ∀ᶠ x : ℂ in 𝓝 0, (1 + x ∈ Complex.slitPlane) ∧ (2 + 2*x ∈ Complex.slitPlane) := by
  have h₁ : ContinuousAt (fun x : ℂ => 1 + x) 0 := by fun_prop
  have h₂ : ContinuousAt (fun x : ℂ => 2 + 2*x) 0 := by fun_prop
  exact (h₁.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))).and
    (h₂.eventually (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])))

/-- Read the stated substitution with the release mathematical selectors. -/
def rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution with
    id := rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:23"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
      .rat (.var "n"),
      .gt (.var "m") (.int (-1)),
      .gt (.int 0) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted.heads : List HeadSemantics := rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution.heads

/-- On a regular source neighborhood, the proposed residual divides by zero. -/
theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let r := rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl coincidentQuotientSample 0 ?_ ?_
      r.integrals.head! (by simp [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, List.head!]) ?_
    · norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, I, P, coincidentQuotientSample, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
      exact ⟨-1/2, by norm_num⟩
    · filter_upwards [sample_real] with v hv
      obtain ⟨h1, h2⟩ := hv
      have h0 : 1 + v ≠ 0 := ne_of_gt h1
      norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, h0, h1, h2]
    · norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, List.head!, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real]
  exact hz (h.2 E hE)

/-- On a regular source neighborhood, the proposed residual divides by zero. -/
theorem rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted.heads rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let r := rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl coincidentQuotientSample 0 ?_ ?_
      r.integrals.head! (by simp [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, List.head!]) ?_
    · norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, I, P, coincidentQuotientSample, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
      exact ⟨-1/2, by norm_num⟩
    · filter_upwards [sample_complex] with v hv
      obtain ⟨h1, h2⟩ := hv
      have h0 : 1 + v ≠ 0 := Complex.slitPlane_ne_zero h1
      norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, h0, h1, h2]
    · norm_num [r, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03Rule023TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, List.head!, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex]
  exact hz (h.2 E hE)

/-- Read the stated substitution with the release mathematical selectors. -/
def rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted : CalculusRule :=
  { rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution with
    id := rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:71"
    conditions := [.eq (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int 1)) (.int 0),
      .rat (.var "n"),
      .gt (.var "m") (.int (-1)),
      .gt (.int 0) (.var "m"),
      .ne (.var "b") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "f") (.int 0)] }

noncomputable def rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted.heads : List HeadSemantics := rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution.heads

/-- On a regular source neighborhood, the proposed residual divides by zero. -/
theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted_not_holds_real :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let r := rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl coincidentQuotientSample 0 ?_ ?_
      r.integrals.head! (by simp [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, List.head!]) ?_
    · norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, I, P, coincidentQuotientSample, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation]
      exact ⟨-1/2, by norm_num⟩
    · filter_upwards [sample_real] with v hv
      obtain ⟨h1, h2⟩ := hv
      have h0 : 1 + v ≠ 0 := ne_of_gt h1
      norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real, h0, h1, h2]
    · norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, List.head!, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads, PowerExtension.real]
  exact hz (h.2 E hE)

/-- On a regular source neighborhood, the proposed residual divides by zero. -/
theorem rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted.heads rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide)
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let r := rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted
  have hz : ¬ r.HoldsOnDomain I P (DefinedWithPowers I P) (ConditionHoldsWithPowers I P) r.body := by
    refine not_holdsOnDomain_of_substitution_residual_undefined (r := r) rfl coincidentQuotientSample 0 ?_ ?_
      r.integrals.head! (by simp [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, List.head!]) ?_
    · norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, I, P, coincidentQuotientSample, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
      exact ⟨-1/2, by norm_num⟩
    · filter_upwards [sample_complex] with v hv
      obtain ⟨h1, h2⟩ := hv
      have h0 : 1 + v ≠ 0 := Complex.slitPlane_ne_zero h1
      norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex, h0, h1, h2]
    · norm_num [r, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitutionAsPrinted, rubi01_01_01_03UnreleasedRule071TwoLinearPowersOverLinearSubstitution, I, P, coincidentQuotientSample, List.head!, Function.update,
        DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, PowerExtension.complex]
  exact hz (h.2 E hE)

end OSR.Rubi

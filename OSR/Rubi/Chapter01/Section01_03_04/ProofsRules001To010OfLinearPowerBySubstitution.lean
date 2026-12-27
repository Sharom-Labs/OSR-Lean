module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_04.StatedRules001To011
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.conditions rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.body rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.result rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.integrals rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "u1") (.int 0)) (by simp [rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_03_04Rule002LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.conditions rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.body rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.result rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.integrals rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "u1") (.int 0)) (by simp [rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.heads rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ => rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.heads rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ => rubi01_03_04Rule004LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.conditions rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.body rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.result rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.integrals rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "u1") (.int 0)) (by simp [rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.heads rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ => rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.heads rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ => rubi01_03_04Rule006LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

theorem rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (K : PowerDerivativeLaws I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.conditions rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.body rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.result rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.integrals rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.substs := by
  refine substitutionHoldsForAllExponents_of_local fun env hcs t hF => ⟨(env "u1")⁻¹, env "u1", ?_⟩
  have h1 : env "u1" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hcs (.ne (.var "u1") (.int 0)) (by simp [rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution])
  have h2 : ∀ v, env "u1" * v * (env "u1")⁻¹ = v := fun v => by field_simp
  simp [rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, K.pow_neg_one, h1, h2]
    at hF ⊢
  refine ⟨by simpa using hasStrictDerivAt_affine 0 (env "u1") t, by tauto, ?_⟩
  field_simp

theorem rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)⟩

theorem rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ => rubi01_03_04Rule010LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)⟩

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.x rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.conditions rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.body rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.result
      rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.integrals rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "g" "h" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.pow (.fn _ (.cons
    (.var_of_affine_substitution K hb) .nil)) (.var rfl) (by decide))

theorem rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_03_04Rule001LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.x rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.conditions rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.body rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.result
      rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.integrals rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "g" "h" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 4) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.pow (.fn _
    (.cons (.var_of_affine_substitution K hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.var_of_affine_substitution K hb)
    .nil)) (.var rfl) (by decide))

theorem rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.heads rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ =>
    rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.heads rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ =>
    rubi01_03_04Rule003LinearPowerTimesTwoPolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.x rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.conditions rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.body rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.result
      rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.integrals rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "g" "h" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 6) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.pow
    (.fn _ (.cons (.var_of_affine_substitution K hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.var_of_affine_substitution K
    hb) .nil)) (.var rfl) (by decide))) (.pow (.fn _ (.cons (.var_of_affine_substitution K hb) .nil)) (.var rfl) (by
    decide))

theorem rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.heads rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ =>
    rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.heads rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution.heads, Heads.isPolynomial, Heads.polynomialDegree], fun E _ =>
    rubi01_03_04Rule005LinearPowerTimesThreePolynomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.x rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.conditions rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.body rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.result
      rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.integrals rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "g" "h" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 2) rfl)))
    fun env hc hb v => .app2 _ (.pow .of_linear_substitution (.var rfl) (by decide)) (.pow (.fn _ (.cons
    (.var_of_affine_substitution K hb) .nil)) (.var rfl) (by decide))

theorem rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_03_04Rule009LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

end OSR.Rubi

module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_05.StatedRules001To020
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AffineSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- rubi732r11U: rewriting as the same integral. -/
theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.conditions
      rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.body rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.result
      rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_real : rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_complex : rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule011LinearPowerTimesPowerOfLinearInArctanhOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- rubi732r12U: rewriting as the same integral. -/
theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.conditions
      rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.body rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.result
      rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_real : rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_complex : rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule012LinearPowerTimesPowerOfLinearInArccothOfLinearUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

/-! Rules whose substitution is `y = a + b x`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.conditions rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.body rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.result
      rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.integrals rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 7) rfl)))
    fun env hc hb v => .app2 _ (.pow (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide)) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .real :=
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule017QuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.conditions rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.body rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.result
      rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.integrals rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ .of_linear_substitution)))
    (.var rfl) (by decide))

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .real :=
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule019LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArctanhOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.x rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.conditions rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.body rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.result
      rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.integrals rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .real :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02 .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitutionCopyFrom07_03_02_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.x rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.conditions rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.body rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.result
      rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.integrals rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.substs :=
  substitutionHoldsForAllExponents_affine K "c" "d" (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i
  := 9) rfl)))
    fun env hc hb v => .app2 _ (.app2 _ (.pow (.linear_of_affine_substitution K hb) (.var rfl) (by decide)) (.pow
    (.quadratic_of_affine_substitution K hb (by simp [DefinedWithPowers]) (by
        have h := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h
        linear_combination h)
    (by
        have h₁ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2.2
        have h₂ := (hc _ (List.mem_of_getElem? (i := 1) rfl)).2.2
        simp only [evalWithPowers, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, K.pow_ofNat]
          at h₁ h₂
        refine mul_left_cancel₀ (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))) ?_
        simp [evalWithPowers, show rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution.x = "x" from rfl, -mul_eq_mul_left_iff]
        linear_combination -env "C" * h₁ + (env "A" * env "d" - env "B" * env "c") * h₂))
    (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.pow
    .of_linear_substitution (.int _) (by decide))))) (.var rfl) (by decide))

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution .real :=
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_05Rule020LinearPowerTimesQuadraticPowerTimesPowerOfLinearInArccothOfLinearSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

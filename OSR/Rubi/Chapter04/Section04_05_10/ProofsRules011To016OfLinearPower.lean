module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_10.StatedRules005To016
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.10: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.5.10 #11: rewriting as the same integral. -/
theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.conditions
      rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.body rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.result
      rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule011LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 4.5.10 #14: rewriting as the same integral. -/
theorem rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.conditions
      rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.body rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.result
      rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule014LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- 4.5.10 #12: pulling the integer powers through. -/
theorem rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.conditions
      rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.body rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.result
      rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "String" = String, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "m" = m, env "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨N0, hi_n⟩, -, ⟨M0, hi_m⟩, -⟩ := hcs
  have hi_n := (I.toInt?_eq _ _).1 hi_n
  subst hi_n
  have hi_m := (I.toInt?_eq _ _).1 hi_m
  subst hi_m
  obtain ⟨h1, h2, h3⟩ := hF
  have hs : ∀ᶠ x in 𝓝 t, I.sin (e + f * x) ≠ 0 := by
    filter_upwards [h2] with x h
    exact fc.csc_ne _ h
  have z1 : ∀ x, I.sin (e + f * x) ≠ 0 → I.fn .csc (e + f * x) ≠ 0 := by
    intro x s0
    simp [fc.csc_eq, *]
  have z2 : ∀ x, I.sin (e + f * x) ≠ 0 → I.sin (e + f * x) ≠ 0 := by
    intro x s0
    exact s0
  have e1 : ∀ x, I.sin (e + f * x) ≠ 0 → 
      b + a * I.sin (e + f * x) = (a + b * I.fn .csc (e + f * x)) * I.sin (e + f * x) := by
    intro x s0
    simp only [fc.csc_eq]
    field_simp
    ring
  have i1 : -(↑N0 : 𝕜) = ((-N0 : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [i1]
  simp only [K.pow_int]
  refine ⟨?_, fun Φ h => ?_⟩
  · constructorm* _ ∧ _
    all_goals
      filter_upwards [hs, h1, h3] with x s0 h1x h3x
      first
        | exact h1x
        | (rw [e1 x s0]; exact K.int_defined _ _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0)))
        | (rw [e1 x s0]; exact Or.inl (zpow_ne_zero _ (mul_ne_zero (K.ne_zero _ _ h3x) (z2 x s0))))
        | exact K.int_defined _ _ (by simp [*])
  have s0 := hs.self_of_nhds
  have h1t := K.ne_zero _ _ h1.self_of_nhds
  have h3t := K.ne_zero _ _ h3.self_of_nhds
  refine h.congr_deriv ?_
  rw [e1 t s0]
  generalize a + b * I.fn .csc (e + f * t) = B1 at *
  clear h
  simp only [fc.csc_eq] at *
  generalize I.sin (e + f * t) = sn at *
  simp only [mul_zpow, zpow_neg]
  field_simp

theorem rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting_holds_real : rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .real :=
  rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting_holds_complex : rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_05_10Rule012LinearPowerTimesPowerOfLinearInCscRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated_holds_real : rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated_holds_complex : rubi04_05_10Rule015LinearPowerTimesPowerOfLinearInSecUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_real : rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated_holds_complex : rubi04_05_10Rule016LinearPowerTimesPowerOfLinearInCscUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

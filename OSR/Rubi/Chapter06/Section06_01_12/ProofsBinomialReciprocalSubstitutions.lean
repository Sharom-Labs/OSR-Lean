module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules001To074
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalSubstitution

/-! # Reciprocal substitution for every exponent -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Reciprocal substitution for every exponent. -/
def rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests : CalculusRule := { rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests"
  conditions := [] }

private theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.x rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.conditions rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.body
      rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.result rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.integrals rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_real : rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_complex : rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule005PowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

/-- Reciprocal substitution for every exponent. -/
def rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests : CalculusRule := { rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests"
  conditions := [] }

private theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.x rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.conditions rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.body
      rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.result rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.integrals rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
      (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_real : rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_complex : rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule006PowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

/-- Reciprocal substitution for every exponent. -/
def rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests : CalculusRule := { rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests"
  conditions := [] }

private theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.x rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.conditions rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.body
      rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.result rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.integrals rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_right_swapped (.variable_pow_of_reciprocal_substitution K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_real : rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_complex : rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule049XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

/-- Reciprocal substitution for every exponent. -/
def rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests : CalculusRule := { rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests"
  conditions := [] }

private theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.x rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.conditions rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.body
      rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.result rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.integrals rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun _ _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_right_swapped (.variable_pow_of_reciprocal_substitution K A R hv) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
      (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide))⟩

theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_real : rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .real :=
  rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_complex : rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule050XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithoutOrderTests_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex PowersOfReciprocalsLaw.complex

/-- Keep the scaled weight in the new integral, rather than splitting its power. -/
def rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight : CalculusRule := { rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionNondegenerate with
  id := "integration.rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight"
  conditions := []
  offCutComplex := []
  offCutReal := []
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals := [("I1", .app2 .mul
    (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1)))) (.var "m"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")))
    (.pow (.pow (.var "x") (.int 2)) (.int (-1))))] }

/-- The changed weight is the old weight evaluated at the inverse substitution. -/
private theorem scaled_weight_at_reciprocal (K : PowerDerivativeLaws I P)
    (env : String → 𝕜) {v : 𝕜} (hv : v ≠ 0) :
    EqualValues I P (Function.update env "x" v) (Function.update env "x" v⁻¹)
      (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))
      (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1)))) (.var "m")) := by
  intro h
  simp [DefinedWithPowers, evalWithPowers, K.pow_neg_one, hv] at h ⊢
  exact h

private theorem rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.conditions rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.body
      rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.result rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.integrals rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun env _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.app2 _ (scaled_weight_at_reciprocal K env hv)
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
        (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide)))⟩

theorem rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_real : rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.HoldsForAllExponents .real :=
  rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_complex : rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule053XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

/-- Keep the scaled weight in the new integral, rather than splitting its power. -/
def rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight : CalculusRule := { rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionNondegenerate with
  id := "integration.rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight"
  conditions := []
  offCutComplex := []
  offCutReal := []
  result := .app2 .mul (.int (-1)) (.var "I1")
  integrals := [("I1", .app2 .mul
    (.app2 .mul (.pow (.app2 .mul (.var "e") (.pow (.var "x") (.int (-1)))) (.var "m"))
      (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))))) (.var "p")))
    (.pow (.pow (.var "x") (.int 2)) (.int (-1))))] }

private theorem rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws (K : PowerDerivativeLaws I P) (R : PowersOfReciprocalsLaw P) :
    SubstitutionHoldsForAllExponents I P "x" rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.conditions rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.body
      rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.result rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.integrals rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.substs :=
  substitutionHoldsForAllExponents_reciprocal K (.inr rfl) fun env _ _ hd =>
    have hv := K.ne_zero_of_variable_pow_occurs "n" (by decide) hd
    ⟨hv, .mul_inv_sq_of_reciprocal_substitution K hv (.app2 _ (scaled_weight_at_reciprocal K env hv)
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl)
        (.app2 _ (.var rfl) (.variable_pow_of_reciprocal_substitution R)))))) (.var rfl) (by decide)))⟩

theorem rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_real : rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.HoldsForAllExponents .real :=
  rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws PowerDerivativeLaws.real PowersOfReciprocalsLaw.real

theorem rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_complex : rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi06_01_12Rule054XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithUnsplitReciprocalWeight_holds_of_laws PowerDerivativeLaws.complex PowersOfReciprocalsLaw.complex

end OSR.Rubi

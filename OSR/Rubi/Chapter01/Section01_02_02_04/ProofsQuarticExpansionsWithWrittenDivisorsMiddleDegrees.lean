module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules047To049OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules050To052OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Toolkit.QuarticExpansionShifts
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Quartic expansions with only the displayed scalar divisors

The powers moved between terms differ by integers. Their bases are nonzero
locally from the source's definedness; no order bound is used.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "f") (.int 0)] }

private theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hn2⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 :=
    by simpa only [Nat.cast_one] using pow_add_neg_nat_eq_div K (m := q) hbb0 1
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "a") (.int 0),
      .ne (.var "f") (.int 0)] }

private theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬f ^ 2 = 0 := by grind
  have hg2 : ¬f = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 :=
    by simpa only [Nat.cast_one] using pow_add_neg_nat_eq_div K (m := q) hbb0 1
  have hp2 : P.pow (f * t) (m + 2) = P.pow (f * t) m * (f * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) (m + 2) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn2 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 :=
    pow_add_neg_nat_eq_div K hba0 4
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + b * t ^ 2 + c * t ^ 4 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

private theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  have hn1 := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + 1) = P.pow (d + e * t ^ 2) q * (d + e * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 :=
    pow_add_neg_nat_eq_div K hba0 4
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (d + e * t ^ 2) q = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  generalize hz3 : a + c * t ^ 4 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex



theorem rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule049XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule050XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

theorem rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule051XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule052XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

end OSR.Rubi

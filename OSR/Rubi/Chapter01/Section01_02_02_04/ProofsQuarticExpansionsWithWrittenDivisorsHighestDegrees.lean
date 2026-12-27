module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules045To046OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsRules047To049OfXPowerAndQuadraticBinomialPowerByExpansion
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
def rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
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
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 :=
    by simpa only [Nat.cast_one] using pow_add_neg_nat_eq_div K (m := q) hbb0 1
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 :=
    pow_add_neg_nat_eq_div K hba0 4
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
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
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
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
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 :=
    pow_add_neg_nat_eq_div K hba0 4
  simp only [hp1]
  clear hba hbb hbc hd1 h1 h2 hp1
  generalize P.pow (f * t) (m + (-4)) = W1 at *
  generalize P.pow (d + e * t ^ 2) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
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

theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 :=
    by simpa only [Nat.cast_one] using pow_add_neg_nat_eq_div K (m := q) hbb0 1
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 :=
    pow_add_neg_nat_eq_div K hba0 2
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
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
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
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
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + e * t ^ 2) (q + (-1)) = P.pow (d + e * t ^ 2) q / (d + e * t ^ 2) ^ 1 :=
    by simpa only [Nat.cast_one] using pow_add_neg_nat_eq_div K (m := q) hbb0 1
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 :=
    pow_add_neg_nat_eq_div K hba0 2
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + e * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (f * t) (m + (-2)) = W2 at *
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
  field_simp
  subst hz2 hz3
  grind

theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex



theorem rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule045XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule046XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

theorem rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Rule047XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Rule048XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules012To039OfXPowerAndQuadraticBinomialPower
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules040To041OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rules042To043OfXPowerAndQuadraticBinomialPowerByExpansion
public import OSR.Toolkit.QuarticExpansionShifts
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
def rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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

theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex


/-- Quartic expansion with only the scalar divisors in the displayed result. -/
def rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors : CalculusRule := { rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors"
    conditions := [.ne (.var "c") (.int 0)] }

private theorem rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.body
        rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.result
      rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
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

theorem rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_holds_of_laws _ _ PowerDerivativeLaws.complex



theorem rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule039XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule040XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

theorem rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule041XPowerTimesQuadraticBinomialPowerOverQuarticTrinomialExpansion]

theorem rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors_instance : QuarticExpansionInstance rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors := by
  apply quartic_expansion_instance_of_defined (by analytic_power_expression)
  all_goals quartic_expansion_values [rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionWithWrittenDivisors, rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansionNondegenerate, rubi01_02_02_04Version4_16Rule042XPowerTimesQuadraticBinomialPowerOverQuarticBinomialExpansion]

end OSR.Rubi

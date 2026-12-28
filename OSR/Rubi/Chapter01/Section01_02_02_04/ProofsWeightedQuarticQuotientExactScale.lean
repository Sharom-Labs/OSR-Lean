module

public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsUnreleasedRules090To091AndVersion4_16Rule055WithPowersOfXAndQuadraticBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion
public import OSR.Rubi.Chapter01.Section01_02_02_04.ProofsVersion4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Expanding a weighted quartic over a quadratic binomial -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- The written coefficient denominators are nonzero; the power shifts require no order test. -/
def rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate with
  id := "integration.rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:55"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.body
      rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule055XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written coefficient denominators are nonzero; the power shifts require no order test. -/
def rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate with
  id := "integration.rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:56"
  conditions := [.ne (.var "d") (.int 0)] }

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.body
      rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (4) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  have hd : d ≠ 0 := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (a * (d ^ 2)⁻¹)).add (h2.const_mul
    ((c * d ^ 2 + a * e ^ 2) * (d ^ 2 * f ^ 4)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (4) hX0 (show m + 4 = m + ((4 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule056XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written coefficient denominators are nonzero; the power shifts require no order test. -/
def rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate with
  id := "integration.rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:57"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.body
      rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  obtain ⟨hd, he⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule057XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- The written coefficient denominators are nonzero; the power shifts require no order test. -/
def rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale : CalculusRule := { rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate with
  id := "integration.rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:58"
  conditions := [.ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.conditions
      rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.body
      rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.result rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale, rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXk hQk
  obtain ⟨hd, he⟩ := hcs
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add (h2.const_mul (-((c * d ^ 2 + a * e ^ 2) *
    (d * e * f ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (2) hX0 (show m + 2 = m + ((2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + c * t ^ 4 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_real : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .real :=
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_complex : rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Version4_16Rule058XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionWithExactScale_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end OSR.Rubi

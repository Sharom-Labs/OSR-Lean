module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules121To161WithLogarithmsAndGeneralForms
import OSR.Toolkit.ReductionRules

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_real_integer_exponents : rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.Holds .real := Toolkit.mul_linear_expansion_holds _ _ _

theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_complex_integer_exponents : rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.Holds .complex := Toolkit.mul_linear_expansion_holds _ _ _

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 5.3.4 #120: splitting into two integrals. -/
theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.conditions
      rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.body rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.result
      rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.integrals := by
  intro env _ t hF
  simp [rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 h2 => ?_⟩
  refine ((h1.const_mul _).fun_add (h2.const_mul _)).congr_deriv ?_
  clear hba hbb hbc hbd hbdi h1 h2
  generalize P.pow (d + e * t ^ 2) q = W1 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f * t) m = W2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : d + e * t ^ 2 = z2 at *
  field_simp

theorem rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_real : rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion.HoldsForAllExponents .real :=
  rubi05_03_04Rule120XPowerTimesQuadraticBinomialPowerTimesLinearInArccotExpansion_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real ArctanDerivativeLaws.real

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #109: rewriting as another integral. -/
theorem rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.conditions
      rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.body rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.result
      rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule121LinearPowerTimesPowerOfLinearInArctanOverQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, ho1, he1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbbi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbb.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbd.self_of_nhds
  have hbbi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbbi h1
  generalize P.pow (a + b * I.arctan (c * t)) p = W1 at *
  generalize P.pow (f + g * t) m = W2 at *
  generalize I.arctan (c * t) = z1 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz3 : a + b * z1 = z3 at *
  field_simp

/-- 5.3.4 #110: rewriting as another integral. -/
theorem rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.conditions
      rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.body rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.result
      rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule122LinearPowerTimesPowerOfLinearInArccotOverQuadraticBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, ⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, he1, hi2, ho2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have ho2n := oc.ne _ _ ho2
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  obtain ⟨hbba0, hbbb0⟩ :=
    hbb.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbci h1
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow (f + g * t) m = W2 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbci0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz1 : f + g * t = z1 at *
  generalize hz6 : a + b * z1 = z6 at *
  field_simp

end

end OSR.Rubi

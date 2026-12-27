module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
import OSR.LinearCombinationOfIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- On the defined domain of #33 its three parameter equations force both
numerator coefficients to vanish. Keep this restriction visible to consumers. -/
theorem rubi06_07_07Rule033ExpTimesSinhPowerTimesPowerOfLinearInCoshRewriting_conditions_imply_h_and_i_eq_zero {f g h i z : ℂ}
    (hsq : f^2 - g^2 = 0) (hsum : h^2 + i^2 = 0) (hc : g*h + f*i = 0)
    (hden : f + g * z ≠ 0) : h = 0 ∧ i = 0 := by
  have hf : f ≠ 0 := by
    intro hf
    subst f
    simp at hsq
    simp [hsq] at hden
  have heq : f^2 * (h^2 - i^2) = 0 := by
    linear_combination h^2 * hsq + (g*h - f*i) * hc
  have hh := (mul_eq_zero.mp heq).resolve_left (pow_ne_zero _ hf)
  have hi : i^2 = 0 := by linear_combination (hsum - hh) / 2
  have hi0 : i = 0 := by simpa using hi
  exact ⟨by simpa [hi0] using hsum, hi0⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #95: splitting into two integrals. -/
theorem rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.conditions
      rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.body rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.result
      rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule103XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc, hbd⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (c * x) ^ 2 = 0 ∨ P.powDefined (1 + (c * x) ^ 2) (-1) :=
    hbc.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbci hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W1 at *
  generalize P.pow (a + b * I.arctan (c * t)) p = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize I.arctan (c * t) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  have hfa2 : 1 + (c * t) ^ 2 = 1 + c ^ 2 * t ^ 2 := by ring
  simp only [hfa1, hfa2] at *
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp
  subst hz4
  grind

/-- 5.3.4 #104: splitting into two integrals. -/
theorem rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.conditions
      rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.body rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.result
      rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule104XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, ho1, hn1⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hg1 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + 2) = P.pow t m * t ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + 2) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

end

end OSR.Rubi

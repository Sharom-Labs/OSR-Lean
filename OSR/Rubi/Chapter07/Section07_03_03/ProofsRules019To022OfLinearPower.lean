module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules001To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 7.3.3 #17: rewriting as another integral. -/
theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.conditions
      rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.body rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.result
      rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨hbb, hbc⟩, hbd⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbci : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n) ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n) ^ 2)) (-1) :=
    hbc.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbci0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbci.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbci h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh (c * P.pow t n)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh (c * P.pow t n) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3) ^ 2) = 1 + (-(c ^ 2 * W3 ^ 2)) := by ring
  simp only [hfa1] at *
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz4 : a + b * z1 = z4 at *
  field_simp

theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_real : rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_complex : rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule019LinearPowerTimesPowerOfLinearInArctanhOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #18: rewriting as another integral. -/
theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.conditions
      rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.body rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.result
      rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, hl1, hi2, ho1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (-(c * P.pow x n)⁻¹ ^ 2) = 0 ∨ P.powDefined
    (1 + (-(c * P.pow x n)⁻¹ ^ 2)) (-1) :=
    hbd.mono fun x h => Or.inl (by have h := ic.arctanh_ne _ h; rwa [sub_eq_add_neg] at h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  clear hba hbb hbc hbd hbe hbdi h1
  generalize P.pow (a + b * I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹)) p = W1 at *
  generalize I.fn UnaryOperation.arctanh ((c * P.pow t n)⁻¹) = z1 at *
  generalize P.pow (d + e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  have hfa1 : 1 + (-(c * W3)⁻¹ ^ 2) = (1 + (-(c ^ 2 * W3 ^ 2))) * (-((c * W3) ^ 2)⁻¹) := by
    field_simp <;> ring
  simp only [hfa1] at *
  have hzW0 : 1 + (-(c ^ 2 * W3 ^ 2)) ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + (-(c ^ 2 * W3 ^ 2)) = zW at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz7 : a + b * z1 = z7 at *
  field_simp

theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_real : rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .real :=
  rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_complex : rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule020LinearPowerTimesPowerOfLinearInArccothOfXPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

omit [CharZero 𝕜] in
/-- 7.3.3 #19: rewriting as the same integral. -/
theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.conditions
      rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.body rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.result
      rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_real : rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_complex : rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule021LinearPowerTimesPowerOfLinearInArctanhOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 7.3.3 #20: rewriting as the same integral. -/
theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.conditions
      rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.body rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.result
      rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  tauto

theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_real : rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .real :=
  rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_complex : rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_03Rule022LinearPowerTimesPowerOfLinearInArccothOfXPowerUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

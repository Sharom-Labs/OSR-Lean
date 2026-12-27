module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_04.StatedRules001To016WithPowersOfLinear
public import OSR.Toolkit.LinearPowerRuleCopies
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1114c9` with the conditions `b ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionCopy with
    id := "integration.rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate"
    conditions := rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionCopy.conditions ++ [.ne (.var "b") (.int 0), .ne (.app2
      .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var
      "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #9: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, ho1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * e + -(a * f) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule009ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1114c11` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionCopy with
    id := "integration.rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate"
    conditions := rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionCopy.conditions ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #11: raising `m` by 1. -/
theorem rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hi1, hi2, hi3, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule011ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1114c10` with the conditions `b c - a d ≠ 0` and `b e - a f ≠ 0`. -/
def rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction with
    id := rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0), .ne
      (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var
      "a") (.var "f")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.4 #10: raising `m` by 1. -/
theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.conditions
      rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.body
        rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.result
      rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate, rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "g" = g, env "h" = h, env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hi1, hl1, hn1, hn2⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp3 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (e + f * t) (p + 1) = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize P.pow (c + d * t) n = W5 at *
  generalize P.pow (e + f * t) p = W6 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : b * e + -(a * f) = w2 at *
  generalize hw3 : m + 1 = w3 at *
  field_simp
  subst hw1 hw2 hw3 hz1 hz2 hz3
  grind

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_real : rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_complex : rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_04Rule010ThreeLinearPowersTimesLinearReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

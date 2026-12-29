module

public import OSR.Rubi.Chapter01.Section01_01_01_02.ProofsRefutationsAtProportionalLinearFactors

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules001To051AndUnreleasedRules038To039AndVersion4_16Rules002To023
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #17: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule017TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule017TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule017TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 1.1.1.2 #21: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule021TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule021TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule021TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- 1.1.1.2 #22: rewriting as the same integral. -/
theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.conditions
      rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.body rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.result
      rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.integrals := by
  intro env _ t hF
  simp [rubi01_01_01_02Rule022TwoLinearPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_real : rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_complex : rubi01_01_01_02Rule022TwoLinearPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule022TwoLinearPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `r1112c19` with the condition `b ≠ 0`. -/
def rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_02Rule019TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule019TwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.var "n") (.int 0)] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #19: raising `m` by 1 and lowering `n` by 1. -/
theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule019TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t) (n + (-1)) = P.pow (c + d * t) n / (c + d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t) (n + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + 1) = W2 at *
  generalize P.pow (c + d * t) n = W3 at *
  generalize P.pow (a + b * t) m = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : m + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1112c20` with the condition `b c - a d ≠ 0`. -/
def rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_02Rule020TwoLinearPowersReduction with
    id := rubi01_01_01_02Rule020TwoLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.int (.var "m"),
    .gt (.int (-1)) (.var "m"),
    .rat (.var "n"),
    .nint (.var "n"),
    .gt (.int 0) (.var "n")] ++ [.ne (.app2 .add (.app2 .mul (.var
      "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.2 #20: raising `m` by 1. -/
theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.result
      rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule020TwoLinearPowersReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "q" = q at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hi1, hl1, -, -, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + 1) = P.pow (a + b * t) m * (a + b * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t) (m + 1) = W1 at *
  generalize P.pow (c + d * t) (n + 1) = W2 at *
  generalize P.pow (a + b * t) m = W3 at *
  generalize P.pow (c + d * t) n = W4 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : m + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_01_01_02Rule020TwoLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_02Rule019TwoLinearPowersReduction_holds_complex : rubi01_01_01_02Rule019TwoLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Rule019TwoLinearPowersReduction, rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_02Rule019TwoLinearPowersReduction_holds_real : rubi01_01_01_02Rule019TwoLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_02Rule019TwoLinearPowersReduction, rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate]) (by simp)
    rubi01_01_01_02Rule019TwoLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

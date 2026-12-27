module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
open Lean.Parser.Tactic

def Section01_01_02_03.sampleWithGivenBDM (b d m : K) (s : String) : K :=
  if s="b" then b else if s="d" then d else if s="m" then m else 1

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #28: rewriting as the same integral. -/
theorem rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_02_03Rule011TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus

/-- `rubi1123r24` with the condition `a ≠ 0`. -/
def rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.var "a") (.var "d"))) (.int 0),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #24: raising `p` by 1. -/
theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨he1, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬c = 0 := by grind
  have hg2 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (c + d * t ^ 2) (p + 1) = P.pow (c + d * t ^ 2) p * (c + d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (a + b * t ^ 2) (p + 1) = W1 at *
  generalize P.pow (c + d * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (a + b * t ^ 2) p = W3 at *
  generalize P.pow (c + d * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2
  grind

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `rubi1123r30` with the condition `a ≠ 0`. -/
def rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction with
    id := rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction.id ++ "Nondegenerate"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.int 2) (.app2 .add (.app2 .add (.var "p") (.var "q")) (.int 1))) (.int 1)) (.int 0),
    .gt (.var "q") (.int 0),
    .ne (.var "p") (.int (-1))] ++ [.ne (.var "a") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.1.2.3 #30: raising `p` by 1 and lowering `q` by 1. -/
theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.conditions
      rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.body
        rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.result
      rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨hn1, he1, ho1, hn2, hn3⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2) (p + 1) :=
    hba.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x ^ 2) (q + (-1)) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).fun_mul (K.hasDerivAt_comp_div (f := fun v => a + b * v ^ 2)
    hd1.self_of_nhds ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v ^ 2) hbb.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (c + d * t ^ 2) (q + (-1)) = P.pow (c + d * t ^ 2) q / (c + d * t ^ 2) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbb0 q (q + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbb0)).symm
  have hp2 : P.pow (a + b * t ^ 2) (p + 1) = P.pow (a + b * t ^ 2) p * (a + b * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2]
  clear hba hbb hd1 hd2 h1 hp1 hp2
  generalize P.pow (c + d * t ^ 2) (q + (-1)) = W1 at *
  generalize P.pow (a + b * t ^ 2) (p + 1) = W2 at *
  generalize P.pow (c + d * t ^ 2) q = W3 at *
  generalize P.pow (a + b * t ^ 2) p = W4 at *
  generalize hz1 : a + b * t ^ 2 = z1 at *
  generalize hz2 : c + d * t ^ 2 = z2 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  generalize hw2 : p + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1 hz2
  grind

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_real : rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts : rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_complex : rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReduction, rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_03Rule007TwoQuadraticBinomialPowersReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction_holds_complex : rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction_holds_real : rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReduction, rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate]) (by simp)
    rubi01_01_02_03Rule013TwoQuadraticBinomialPowersReductionNondegenerate_holds_real.off_all_cuts_real

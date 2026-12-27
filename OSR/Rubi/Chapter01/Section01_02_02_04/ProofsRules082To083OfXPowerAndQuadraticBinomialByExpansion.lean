module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules073To084OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Toolkit.QuarticRuleCopies
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.NonzeroLinears

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.2.4 #83 fails over `ℝ` at `a = 0`, `p = -2`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion_not_holds_real : ¬rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsForAllExponents .real := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts_real <| by
  show ¬rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion.HoldsOffAllCuts .real
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion h (by simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, List.lookup])
    (fun s => if s = "a" then 0 else if s = "p" then -2 else 1)
    (by real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hΦ

end

section
open OSR OSR.Calculus

/-- `r1224c83` with the condition `c d^2 + a e^2 - b d e ≠ 0`. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy with
    id := "integration.rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate"
    conditions := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy.conditions ++ [.ne (.app2 .add (.app2 .add (.app2
      .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul
      (.var "b") (.var "d")) (.var "e")))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2))))
      (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #83: splitting into two integrals. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionCopy, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hn1, hl1, ho1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (a + b * t ^ 2 + c * t ^ 4) p *
    (a + b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (a + b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (f * t) (m + (-2)) = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  generalize hw2 : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = w2 at *
  field_simp
  subst hw1 hw2 hz2 hz3
  grind

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex
    Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

section
open OSR OSR.Calculus

/-- `r1224c82` with the condition `c d^2 + a e^2 ≠ 0`. -/
def rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate : CalculusRule :=
  { rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion with
    id := rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion.id ++ "Nondegenerate"
    conditions := [.gt (.int (-1)) (.var "p"),
    .gt (.var "m") (.int 2)] ++ [.ne (.app2 .add (.app2 .mul (.var
      "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int
      0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.4 #82: splitting into two integrals. -/
theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0)
    (ord2 : (∀ a, I.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
      ∀ a, I.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.conditions
      rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.body
        rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.result
      rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate, rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hl2, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hl2 := ord2.2 _ hl2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-4)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-4) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + c * t ^ 4) (p + 1) = P.pow (a + c * t ^ 4) p * (a + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (f * t) (m + (-4)) = P.pow (f * t) m / (f * t) ^ 4 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-4)) 4 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (f * t) (m + (-4)) = W2 at *
  generalize P.pow (a + c * t ^ 4) p = W3 at *
  generalize P.pow (f * t) m = W4 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : a + c * t ^ 4 = z2 at *
  generalize hz3 : d + e * t ^ 2 = z3 at *
  generalize hw1 : c * d ^ 2 + a * e ^ 2 = w1 at *
  field_simp
  subst hw1 hz2 hz3
  grind

theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_real : rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.real_linear_ne_zero_of_two_lt_or_lt_neg_two

theorem rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_complex : rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule082XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one Toolkit.complex_linear_ne_zero_of_two_lt_or_lt_neg_two

end

end OSR.Rubi

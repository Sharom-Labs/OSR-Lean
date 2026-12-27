module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules022To029OfThreeLinearPowers
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules026To034AndVersion4_16Rule027OfThreeLinearPowersByReduction
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1113r29` with the conditions `d ≠ 0` and `f ≠ 0`. -/
def rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction with
    id := rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction.id ++ "Nondegenerate"
    conditions := [.gt (.var "m") (.int 1),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 1)) (.int 0),
    .int (.app2 .mul (.int 2) (.var "m")),
    .int (.app2 .mul (.int 2) (.var "n")),
    .int (.app2 .mul (.int 2) (.var "p"))] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.3 #29: lowering `m` by 2. -/
theorem rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.conditions
      rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.result
      rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨hl1, hn1, hi1, hi2, hi3, hn2, hn3⟩ := hcs
  have hl1 := ord.1 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (c + d * x) (n + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd4 : ∀ᶠ x in 𝓝 t, P.powDefined (e + f * x) (p + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => a + b * v) hd2.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => c + d * v) hd3.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => e + f * v) hd4.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).mul_const _).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp2 : P.pow (a + b * t) (m + (-2)) = P.pow (a + b * t) m / (a + b * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (c + d * t) (n + 1) = P.pow (c + d * t) n * (c + d * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp4 : P.pow (e + f * t) (p + 1) = P.pow (e + f * t) p * (e + f * t) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  simp only [hp1, hp2, hp3, hp4]
  clear hba hbb hbc hd1 hd2 hd3 hd4 h1 hp1 hp2 hp3 hp4
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize P.pow (a + b * t) (m + (-2)) = W2 at *
  generalize P.pow (c + d * t) (n + 1) = W3 at *
  generalize P.pow (e + f * t) (p + 1) = W4 at *
  generalize P.pow (a + b * t) m = W5 at *
  generalize P.pow (c + d * t) n = W6 at *
  generalize P.pow (e + f * t) p = W7 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hz2 : c + d * t = z2 at *
  generalize hz3 : e + f * t = z3 at *
  generalize hw1 : m + n + p + 1 = w1 at *
  field_simp
  subst hw1 hz1 hz2 hz3
  grind

theorem rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate_holds_real : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate_holds_complex : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) <|
  rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction_holds_complex : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction, rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy]) (by simp)
    rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction_holds_real : rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate) rfl []
    (by simp [rubi01_01_01_03Version4_16Rule029ThreeLinearPowersReduction, rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate, rubi01_01_01_03Rule032ThreeLinearPowersReductionCopy]) (by simp)
    rubi01_01_01_03Rule032ThreeLinearPowersReductionNondegenerate_holds_real.off_all_cuts_real

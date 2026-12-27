module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.2.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `r1222c10` with the condition `b ≠ 0`. -/
def rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int (-1)) (.var "p")] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #10: lowering `m` by 2 and raising `p` by 1. -/
theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, hl1, hn1⟩ := hcs
  have hl1 := ord.2 _ hl1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hg1 : ¬p + 1 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d * v) hd3.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_neg).fun_add
    (h1.const_mul _)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1222c11` with the condition `c ≠ 0`. -/
def rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 4) (.var "p"))) (.int 1)) (.int 0)] ++ [.ne (.var "c") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.2.2 #11: lowering `m` by 2. -/
theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e3 (x : 𝕜) : P.pow x 3 = x ^ 3 := by exact_mod_cast K.pow_int x 3
  simp only [e3] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1, hn2⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-3)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-3) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-3)) = P.pow (d * t) m / (d * t) ^ 3 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-3)) 3 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + (-2)) = P.pow (d * t) m / (d * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-3)) = W3 at *
  generalize P.pow (d * t) (m + (-2)) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 4 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus

/-- `r1222c12` with the condition `b ≠ 0`. -/
def rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate : CalculusRule :=
  { rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction with
    id := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.id ++ "Nondegenerate"
    conditions := [.nint (.var "p"),
    .gt (.int 0) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))] ++ [.ne (.var "b") (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 1.2.2.2 #12: raising `m` by 2. -/
theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.conditions
      rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.body
        rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.result
      rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have e4 (x : 𝕜) : P.pow x 4 = x ^ 4 := by exact_mod_cast K.pow_int x 4
  simp only [e4] at *
  obtain ⟨hba, hbb⟩ := hF
  obtain ⟨-, ho1, hn1⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + 2) :=
    hba.mono fun x h => K.defined_of_eq_add_int (2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (b * x ^ 2 + c * x ^ 4) (p + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬m + 2 * p + 1 = 0 := by grind
  have hg2 : ¬d ^ 2 = 0 := by grind
  have hg3 : ¬d = 0 := by grind
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (((((K.hasDerivAt_comp_div (f := fun v => d * v) hd2.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => b * v ^ 2 + c * v ^ 4) hd3.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).fun_add
    (((hasDerivAt_id' t).fun_pow 4).const_mul _)))).mul_const _).fun_add
    ((h1.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = P.pow (b * t ^ 2 + c * t ^ 4) p *
    (b * t ^ 2 + c * t ^ 4) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d * t) (m + (-1)) = P.pow (d * t) m / (d * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (d * t) (m + 2) = P.pow (d * t) m * (d * t) ^ 2 :=
    K.pow_eq_pow_mul_of_eq_add_nat hba0 _ _ 2 (by push_cast; ring)
  simp only [hp1, hp2, hp3]
  clear hba hbb hd1 hd2 hd3 h1 hp1 hp2 hp3
  generalize P.pow (b * t ^ 2 + c * t ^ 4) (p + 1) = W1 at *
  generalize P.pow (b * t ^ 2 + c * t ^ 4) p = W2 at *
  generalize P.pow (d * t) (m + (-1)) = W3 at *
  generalize P.pow (d * t) (m + 2) = W4 at *
  generalize P.pow (d * t) m = W5 at *
  have hba_d : d ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz2 : b * t ^ 2 + c * t ^ 4 = z2 at *
  generalize hw1 : m + 2 * p + 1 = w1 at *
  field_simp
  subst hw1 hz2
  grind

theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_real : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.HoldsOffAllCuts .complex
  :=
  rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex StrictOrderLaws.complex

theorem rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_complex : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate.HoldsForAllExponents .complex
  := .of_off_all_cuts (by decide) rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule010XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule010XPowerTimesQuarticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule011XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule011XPowerTimesQuarticPowerReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction_holds_complex : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction_holds_real : rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate) rfl []
    (by simp [rubi01_02_02_02Rule012XPowerTimesQuarticPowerReduction, rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate]) (by simp)
    rubi01_02_02_02Rule012XPowerTimesQuarticPowerReductionNondegenerate_holds_real.off_all_cuts_real

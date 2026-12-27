module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules112To115AndUnreleasedRules119To120AndVersion4_16Rules011To084OfXPowerWithGeneralForms
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerSuccSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.4 #69: rewriting as another integral. -/
theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions
      rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result
      rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n, env "n2" = n2, env "p" = p, env "q" = q at *
  simp only [K.pow_two] at *
  obtain ⟨⟨hba, hbb, hbc⟩, ⟨hbd, hbe⟩, hbf⟩ := hF
  obtain ⟨he1, hn1, hi1, ho1, -, hi2, -, -⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd0 := K.ne_zero _ _ hbd.self_of_nhds
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbf0 := K.ne_zero _ _ hbf.self_of_nhds
  refine ⟨by tauto, fun Φ h1 => ?_⟩
  refine (h1).congr_deriv ?_
  have hbbw := al.ne_zero _ _ hbb.self_of_nhds
  have hp1 : P.pow t (2 * n) = (P.pow t n) ^ 2 := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (2) (0) (0) (2 * n) hbb.self_of_nhds hbb.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_ofNat, mul_one, pow_zero]
  simp only [hp1]
  clear hba hbb hbc hbd hbe hbf h1 hp1
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W1 at *
  generalize P.pow (d + e * P.pow t n) q = W2 at *
  generalize P.pow (f * t) m = W3 at *
  generalize P.pow t (2 * n) = W4 at *
  generalize P.pow t n = W5 at *
  have hba_f : f ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz3 : d + e * W5 = z3 at *
  generalize hz6 : a + b * W5 + c * W4 = z6 at *
  generalize hw1 : b ^ 2 + -(4 * a * c) = w1 at *
  field_simp

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real :=
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real StrictOrderLaws.real

theorem rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule069XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    StrictOrderLaws.complex

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    trivial rfl))) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 2) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule077XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.x rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 1) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 1) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution .real :=
  rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_03_04Version4_16Rule078XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules003To114AndVersion4_16Rules079To080
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.RootLeaves
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 3) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 3)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _
    (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 3) rfl)))
    trivial rfl))) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _
    (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial,
    trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads], fun E _ =>
    rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads], fun E _ =>
    rubi01_02_03_04Rule085XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.x rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 2) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2)
    rfl))) trivial rfl))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_eq_two_mul (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 2) rfl)))
    (hc _ (List.mem_of_getElem? (i := 0) rfl))) ⟨trivial, trivial⟩ (K.evalWithPowers_two_mul_parameter (hc _
    (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.heads], fun E _ =>
    rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution.heads], fun E _ =>
    rubi01_02_03_04Rule086XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 2) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.app2 _ (.var rfl) (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc
    _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule081XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.x rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.conditions rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.body rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.result
      rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.integrals rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl)
    (.app2 _ (.var rfl) (.root_pow K r))) (.var rfl) (by decide))) (.pow (.app2 _ (.var rfl) (.app2
    _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem? (i := 0) rfl)))))) (.var
    rfl) (by decide))

theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule082XPowerTimesTwoBinomialPowersSubstitution.heads]) _ rfl)⟩

end

/-! Roots of a linear term -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.x rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.conditions rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.body rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.result
      rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.integrals rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"f", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 7) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 4) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.app2 _ (.var rfl)
    (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.var rfl) (by decide))) (.pow (.app2 _ (.app2 _ (.var
    rfl) (.mul_pow_integer_parameter_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl))) (hc _
    (List.mem_of_getElem? (i := 2) rfl)))) (.mul_pow_two_mul_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 7) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl)) (hc _
    (List.mem_of_getElem? (i := 0) rfl)))) (.var rfl) (by decide))

theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_04Rule025XPowerTimesBinomialPowerTimesTrinomialPowerSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12, H13⟩, ⟨H14, H15⟩, H16⟩ := hF
  exact ⟨⟨⟨H11, H12, H13⟩, ⟨H12, H15⟩, H16⟩, rfl⟩

theorem rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting.heads], fun E _ => rubi01_02_03_04Rule093XPowerTimesBinomialPowerTimesTrinomialPowerRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rubi 4.17.3.0 1.2.3.4 #89, with b^2 - 4 a c ≥ 0. -/
def rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:89"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "b", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .nrat (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 202898
  description := "Rubi 4.17.3.0 1.2.3.4 #89"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#89"

/-- The heads `rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.body rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.result rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, H1, -, H2, H3, H4, H5, H6, H7, H8, H9, Hg1⟩ := hc
  obtain ⟨⟨H10, H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H15 (by linear_combination h)
  have hn2 : 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow x n ^ 2 * c + P.pow x n * b + a) = 4 * c * (P.pow x n ^ 2
        * c + P.pow x n * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H9)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c
      * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨H10, H11, H12⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H11⟩, hn4⟩, ⟨H10, H11, H12⟩,
      ⟨(L.rootDefined_of_nonneg _ Hg1), H11⟩, hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg1),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, (L.rootDefined_of_nonneg _ Hg1),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X4 + 2 * c * X2 = D1 at *
  generalize eD2 : b + X4 + 2 * c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.heads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads],
      fun E _ => rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.heads rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate.heads, rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansion.heads],
      fun E _ => rubi01_02_03_04Rule089XPowerTimesBinomialPowerOverTrinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- Rubi 4.17.3.0 1.2.3.4 #90, with -a c ≥ 0. -/
def rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate"; legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I1")) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "c") (.pow (.app2 .mul (.int 2) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2))) (.int (-1)))) (.var "I2"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.var "x") (.var "n")))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 2)) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
  independent := ["f", "m", "d", "e", "n", "q", "a", "c", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .nrat (.var "n"),
    .ne (.var "f") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "c") (.int 0),
    .ge (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "c")) (.int 0)]
  priority := 202899
  description := "Rubi 4.17.3.0 1.2.3.4 #90"
  provenance := releaseProvenance "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p.m#90"

/-- The heads `rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.heads : List HeadSemantics := rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.body rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.result rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "q" = q,
      env "a" = a, env "c" = c, env "n2" = n2 at *
  obtain ⟨rfl, -, H1, H2, H3, H4, H5, H6, H7, Hg1⟩ := hc
  obtain ⟨⟨H8, H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => H12 (by linear_combination h)
  have hn2 : c * (P.pow x n ^ 2 * c + a) ≠ 0 := by
    rw [show c * (P.pow x n ^ 2 * c + a) = c * (P.pow x n ^ 2 * c + a) by ring]
    exact mul_ne_zero (H7) (hn1)
  have hn3 : P.pow x n * c - I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c + I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn4 : I.root (-1 * a * c) 2 + -1 * c
      * P.pow x n ≠ 0 := fun h => hn3 (by linear_combination -h)
  have hn5 : P.pow x n * c + I.root (-1 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (P.pow x n * c - I.root (-1 * a * c) 2) * h + 1
        * L.root_sq _ (L.rootDefined_of_nonneg _ Hg1))
  have hn6 : I.root (-1 * a * c) 2 + c * P.pow x n ≠ 0 := fun h => hn5 (by linear_combination h)
  have hn7 : 2 * I.root (-1 * a * c) 2 ≠ 0 := by
    rw [show 2 * I.root (-1 * a * c) 2 = 2 * I.root (-1 * a * c) 2 by ring]
    exact mul_ne_zero (by norm_num) ((L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7))))
  refine ⟨⟨⟨⟨H8, H9, H10⟩, ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn4⟩, ⟨H8, H9, H10⟩,
      ⟨(L.rootDefined_of_nonneg _ Hg1), H9⟩, hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg1), hn7⟩,
      (L.rootDefined_of_nonneg _ Hg1), hn7⟩, ?_⟩
  have hx1 : I.root (-1 * a
      * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg1) (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H7)))
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg1)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow (d + e * X2) q = X3 at *
  generalize I.root (-1 * a * c) 2 = X4 at *
  have hd_hs1 : -c ≠ 0 := by simp only [ne_eq, neg_eq_zero, not_false_eq_true, *]
  obtain rfl : a = X4 ^ 2 / -c := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : X4 + -1 * c * X2 = D1 at *
  generalize eD2 : X4 + c * X2 = D2 at *
  generalize eD3 : X4 ^ 2 / -c + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads],
      fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.heads rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.heads, rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansion.heads],
      fun E _ => rubi01_02_03_04Rule090XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction with
  id := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.conditions ++ [.ne (.var "n") (.int 0)]}

/-- The heads `rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.heads

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.conditions rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.body
        rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.result rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, ⟨k1, hi1⟩, Ho1, H2, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H15 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n
      * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H15) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n
      * b + a)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1
      * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H15)
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1) k1 ((L.pow.ne_zero _ _ H15))
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, ])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + P.pow x n
      * b + a) ^ k1 * (P.pow x n ^ 2 * c + P.pow x n * b + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H15))
      (by push_cast; ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n
          * b + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 4 * a * c - b ^ 2 ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn4 : a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * f * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * f * n
        * (k1 : 𝕜) * (4 * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H2))
        (H10)) (hn2)) (hn3)
  have hn5 : a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) ≠ 0 := by
    rw [show a * n * ((k1 : 𝕜) - 1 + 1) * (b ^ 2 + -1 * 4 * a * c) = (-1) * a * n * (k1 : 𝕜) * (4
        * a * c - b ^ 2) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (H10)) (hn2)) (hn3)
  refine ⟨⟨⟨H11, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, ⟨⟨⟨⟨hp2.1, ⟨H12, hp1.1⟩, hp7.1⟩, H12⟩, hn4⟩, hn5⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H12)
  have hn6 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn7 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + X2 * b + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + X2 * b + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  generalize eD3 : b ^ 2 + -1 * 4 * a * c = D3 at *
  field_simp
  subst eD1 eD2 eD3
  ring

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.heads rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.heads, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.heads], fun E _ =>
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.heads rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate.heads, rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReduction.heads], fun E _ =>
    rubi01_02_03_04Rule091XPowerTimesBinomialTimesTrinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

/-- `rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction` where the denominators of the result are not zero. -/
def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate : CalculusRule := {rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction with
  id := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.id ++ "Nondegenerate"
  conditions := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.conditions ++ [.ne (.var "n") (.int 0)]}

/-- The heads `rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.heads : List HeadSemantics := rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.heads

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.conditions rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.body
        rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.result rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "d" = d, env "e" = e, env "n" = n, env "a" = a,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, -, ⟨k1, hi1⟩, Ho1, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain rfl : p = (k1 : 𝕜) - 1 := by linear_combination hi1
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := f * x) (e := m + 1) (r := P.pow (f * x) m * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := f * x) (e := m + 1 + -1) (r := P.pow (f * x) m) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H12 ⊢
  have hn1 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hz1 : (P.pow x n ^ 2 * c + a) ^ (k1 - 1) = (P.pow x n ^ 2 * c + a) ^ k1 * (P.pow x n ^ 2
      * c + a)⁻¹ := zpow_eq_of_exponent_shift (n := k1) hn1 1 (-1) (by ring) (by simp only [zpow_neg, zpow_ofNat,
      pow_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1 * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) (L.pow.ne_zero _ _ H12)
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  have hp7 := L.pow_eq_of_zpow_eq (v := a + c * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1) (r := (P.pow x n ^ 2
      * c + a) ^ k1) k1 ((L.pow.ne_zero _ _ H12))
      (by ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, ])
  have hp8 := L.pow_eq_of_zpow_eq (v := a + c
      * P.pow x n ^ 2) (e := (k1 : 𝕜) - 1 + 1 + -1) (r := (P.pow x n ^ 2 * c + a) ^ k1
      * (P.pow x n ^ 2 * c + a)⁻¹) (k1 - 1) ((L.pow.ne_zero _ _ H12))
      (by push_cast; ring) (by
      rw [show a + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + a) by ring, hz1])
  simp only [hp6.2, hp7.2, hp8.2]
  have hn2 : (k1 : 𝕜) ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn3 : 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * f * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * f * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H1)) (H8)) (hn2)
  have hn4 : 2 * a * n * ((k1 : 𝕜) - 1 + 1) ≠ 0 := by
    rw [show 2 * a * n * ((k1 : 𝕜) - 1 + 1) = 2 * a * n * (k1 : 𝕜) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (H8)) (hn2)
  refine ⟨⟨⟨H9, hp1.1, hp7.1⟩, H10⟩, ⟨⟨⟨⟨hp2.1, hp1.1, hp7.1⟩, H10⟩, hn3⟩, hn4⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn5 : P.pow x n ^ 2 * c + a ≠ 0 := fun h => hn1 (by linear_combination h)
  have hn6 : (k1 : 𝕜) - 1 + 1 ≠ 0 := fun h => hn2 (by linear_combination h)
  generalize P.pow (f * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize (X2 ^ 2 * c + a) ^ k1 = X3 at *
  generalize eD1 : X2 ^ 2 * c + a = D1 at *
  generalize eD2 : (k1 : 𝕜) - 1 + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.heads rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.heads, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.heads rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate.heads, rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReduction.heads], fun E _ =>
    rubi01_02_03_04Rule092XPowerTimesBinomialTimesBinomialPowerReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed monomial extraction, where the powers of the new base `x` have values. -/
def rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts"
  offCutComplex := [.var "x"]
  description := "Monomial power extraction away from the cut of x" }

def rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `m = 1`, `n = 3`, `p = q = 1/2`, `n2 = 6`, `k(q) = 0`, other coefficients `1`, at `x = 1`. -/
theorem rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts.heads rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewritingAwayFromBranchCuts, rubi01_02_03_04Rule003TwoXPowersTimesTrinomialPowerRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize I.ext.fn "k" [q] = j at hc hF ⊢
  casesm* _ ∧ _
  subst n2
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = (k : ℂ) := by assumption
  refine ⟨⟨.of_forall (fun _ => trivial), HasNonzeroDerivativeNear.var t⟩, fun cut => ?_⟩
  let U : ℂ → ℂ := fun x => e * P.pow x n
  have hv (r : ℂ) : P.powDefined t r := .inl cut
  have ho (r : ℂ) : P.powDefined 1 r := .inl (by simp [Complex.mem_slitPlane_iff])
  have ht : t ≠ 0 := Complex.slitPlane_ne_zero cut
  have ha : P.powDefined (f * t) m := by assumption
  have hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 f := by assumption
  obtain ⟨haD, -, haE⟩ := O.scale f t m hscale ha
  have hU : P.powDefined (U t) q := by assumption
  have l : HasLogarithmicDerivativeAt (fun x : ℂ => x) t⁻¹ t :=
    ⟨ht, (hasDerivAt_id' t).congr_deriv (by simp [ht])⟩
  have h10 : P.pow 1 0 = 1 := pow_one_zero L
  have idU : ∀ᶠ x in 𝓝 t, U x = e * P.pow x n * P.pow 1 0 * P.pow 1 0 :=
    .of_forall fun _ => by simp only [U, h10, mul_one]
  have hOne := HasLogarithmicDerivativeAt.const (c := (1 : ℂ)) one_ne_zero t
  obtain ⟨b0, hD, hN, dh, he⟩ := L.hasDerivAt_product_pow_factor_zero (k := k) (e := q + -1 * (k : ℂ)) rfl idU hU l hOne hOne hv ho ho
  simp only [zero_mul, pow_one_zero L, mul_one] at hN dh he
  have eSum := (L.alg.add t m (n * q) (hv _) (hv _)).2
  have dk := L.pow.int_defined e k b0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | apply And.intro
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | exact hD | exact hN | exact dk | apply And.intro
  · simpa only [L.pow.pow_int, mul_assoc, mul_zero, U, P] using dh.const_mul (P.pow f m)
  · rw [haE, eSum]
    simp only [L.pow.pow_int]
    dsimp only [U, P] at he
    linear_combination (P.pow f m * P.pow t m * P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p) * he

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed monomial extraction, where the powers of the new base `x` have values. -/
def rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewriting with
  id := "integration.rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts"
  offCutComplex := [.var "x"]
  description := "Monomial power extraction away from the cut of x" }

def rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `m = 1`, `n = 3`, `p = q = 1/2`, `n2 = 6`, `k(q) = 0`, other coefficients `1`, at `x = 1`. -/
theorem rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have O := InterpretationLawsNearPoint.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewritingAwayFromBranchCuts, rubi01_02_03_04Rule004TwoXPowersTimesBinomialPowerRewriting, List.mem_singleton, forall_eq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "f" = f, env "m" = m, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c, env "n2" = n2, env "p" = p at hc hF ⊢
  generalize I.ext.fn "k" [q] = j at hc hF ⊢
  casesm* _ ∧ _
  subst n2
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, j = (k : ℂ) := by assumption
  refine ⟨⟨.of_forall (fun _ => trivial), HasNonzeroDerivativeNear.var t⟩, fun cut => ?_⟩
  let U : ℂ → ℂ := fun x => e * P.pow x n
  have hv (r : ℂ) : P.powDefined t r := .inl cut
  have ho (r : ℂ) : P.powDefined 1 r := .inl (by simp [Complex.mem_slitPlane_iff])
  have ht : t ≠ 0 := Complex.slitPlane_ne_zero cut
  have ha : P.powDefined (f * t) m := by assumption
  have hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 f := by assumption
  obtain ⟨haD, -, haE⟩ := O.scale f t m hscale ha
  have hU : P.powDefined (U t) q := by assumption
  have l : HasLogarithmicDerivativeAt (fun x : ℂ => x) t⁻¹ t :=
    ⟨ht, (hasDerivAt_id' t).congr_deriv (by simp [ht])⟩
  have h10 : P.pow 1 0 = 1 := pow_one_zero L
  have idU : ∀ᶠ x in 𝓝 t, U x = e * P.pow x n * P.pow 1 0 * P.pow 1 0 :=
    .of_forall fun _ => by simp only [U, h10, mul_one]
  have hOne := HasLogarithmicDerivativeAt.const (c := (1 : ℂ)) one_ne_zero t
  obtain ⟨b0, hD, hN, dh, he⟩ := L.hasDerivAt_product_pow_factor_zero (k := k) (e := q + -1 * (k : ℂ)) rfl idU hU l hOne hOne hv ho ho
  simp only [zero_mul, pow_one_zero L, mul_one] at hN dh he
  have eSum := (L.alg.add t m (n * q) (hv _) (hv _)).2
  have dk := L.pow.int_defined e k b0
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | apply And.intro
  · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]
    repeat' first | assumption | exact hv _ | exact hD | exact hN | exact dk | apply And.intro
  · simpa only [L.pow.pow_int, mul_assoc, mul_zero, U, P] using dh.const_mul (P.pow f m)
  · rw [haE, eSum]
    simp only [L.pow.pow_int]
    dsimp only [U, P] at he
    linear_combination (P.pow f m * P.pow t m * P.pow (a + c * P.pow t (2 * n)) p) * he

end

end OSR.Rubi

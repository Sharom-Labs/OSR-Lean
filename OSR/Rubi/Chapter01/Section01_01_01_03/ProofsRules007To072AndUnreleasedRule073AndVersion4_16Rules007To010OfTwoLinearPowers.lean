module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.x rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.conditions rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.body rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.result
      rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.integrals rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"b", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 3) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.x rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.conditions rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.body rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.result
      rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.integrals rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads rubi01_01_01_03Rule072ThreeLinearPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule072ThreeLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads rubi01_01_01_03Rule072ThreeLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule072ThreeLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule072ThreeLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.x rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.conditions rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.body rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.result
      rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.integrals rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 4) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 1) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.conditions rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.body rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.result rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := n) (r := P.pow (-(b * c) / d + b
      * x) (n + 1) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := p + 1) (r := P.pow (f * x) p * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, ⟨hp1.1, H8⟩, hp2.1⟩, H6, ?_⟩
  have hx1 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (-(b * c) / d + b * x) (n + 1) = X3 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  field_simp
  subst eD1
  field_simp

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.heads rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.heads], fun E _ => rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.heads rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion.heads], fun E _ => rubi01_01_01_03Rule011TwoLinearPowersTimesXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.conditions rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.body rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.result rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, hq2, -, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : a = -(b * c) / d := (eq_div_iff (H4)).2 (by linear_combination hq1)
  obtain rfl : m = n + 1 := by linear_combination hq2
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := -(b * c) / d + b * x) (e := n) (r := P.pow (-(b * c) / d + b
      * x) (n + 1) * (-(b * c) / d + b * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := f * x) (e := p + 1) (r := P.pow (f * x) p * (f * x)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  refine ⟨⟨⟨⟨hp1.1, H8⟩, H9⟩, ⟨hp1.1, H8⟩, hp2.1⟩, H6, ?_⟩
  have hx1 : -(b * c) / d + b * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (f * x) p = X2 at *
  generalize P.pow (-(b * c) / d + b * x) (n + 1) = X3 at *
  generalize eD1 : -(b * c) / d + b * x = D1 at *
  field_simp
  subst eD1
  field_simp

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.heads rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.heads], fun E _ => rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.heads rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion.heads], fun E _ => rubi01_01_01_03Version4_16Rule010TwoLinearPowersTimesXPowerExpansion_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction with
  id := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.var "f")) (.app2 .mul
      (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0), .ne (.app2 .add (.var "p")
      (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * f + -1 * d * e = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_03Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction with
  id := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "c") (.var "f"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "e"))) (.int 0), .ne (.app2 .add
      (.var "p") (.int 1)) (.int 0)]}

/-- The heads `rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.result rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
    AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "e" = e,
      env "f" = f, env "p" = p at *
  obtain ⟨-, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨H7, H8⟩ := hF
  have hp1 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := e + f * x) (e := p + 1) (r := P.pow (e + f * x) p * (e + f
      * x)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := e + f * x) (e := p + 1 + -1) (r := P.pow (e + f * x) p) 1 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H7, hp2.1⟩, ⟨⟨⟨hp1.1, hp2.1⟩, mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩,
      mul_ne_zero (mul_ne_zero (H4) (H6)) (H5)⟩, ?_⟩
  generalize P.pow (c + d * x) n = X1 at *
  generalize P.pow (e + f * x) p = X2 at *
  generalize eD1 : p + 1 = D1 at *
  generalize eD2 : c * f + -1 * d * e = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_03Version4_16Rule007LinearTimesTwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

end OSR.Rubi

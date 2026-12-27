module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_02.StatedRules025To050AndUnreleasedRule040AndVersion4_16Rules016To032
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.RootSubstitution
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_01_02Rule043TwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_02Rule043TwoLinearPowersSubstitution.x rubi01_01_01_02Rule043TwoLinearPowersSubstitution.conditions rubi01_01_01_02Rule043TwoLinearPowersSubstitution.body rubi01_01_01_02Rule043TwoLinearPowersSubstitution.result
      rubi01_01_01_02Rule043TwoLinearPowersSubstitution.integrals rubi01_01_01_02Rule043TwoLinearPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  D.exists_rat_eq_of_denominator_defined (hc _ (List.mem_of_getElem? (i := 4) rfl)).1)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 5) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_01_02Rule043TwoLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads rubi01_01_01_02Rule043TwoLinearPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_02Rule043TwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_02Rule043TwoLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads rubi01_01_01_02Rule043TwoLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_02Rule043TwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_02Rule043TwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.x rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.conditions rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.body rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.result
      rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.integrals rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  D.exists_rat_eq_of_denominator_defined (hc _ (List.mem_of_getElem? (i := 5) rfl)).1)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _
    (List.mem_of_getElem? (i := 6) rfl)))) (.var rfl) (by decide))

theorem rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads, Heads.denominator], fun E hE => rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_01_02UnreleasedRule040TwoLinearPowersSubstitution.heads]) _ rfl)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_02Rule025TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule025TwoLinearPowersReduction.conditions rubi01_01_01_02Rule025TwoLinearPowersReduction.body rubi01_01_01_02Rule025TwoLinearPowersReduction.result rubi01_01_01_02Rule025TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule025TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule025TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Hg1, Ho1, -, -, -, H1, H2⟩ := hc
  obtain ⟨H3, H4⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H3 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H4 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * (m + 1) ≠ 0 := by
    rw [show b * (m + 1) = b * (m + 1) by ring]
    exact mul_ne_zero (H1) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H4⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H4)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule025TwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule025TwoLinearPowersReduction.heads rubi01_01_01_02Rule025TwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule025TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule025TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_01_02Rule025TwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule025TwoLinearPowersReduction.heads rubi01_01_01_02Rule025TwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule025TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule025TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_01_02Rule028TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule028TwoLinearPowersReduction.conditions rubi01_01_01_02Rule028TwoLinearPowersReduction.body rubi01_01_01_02Rule028TwoLinearPowersReduction.result rubi01_01_01_02Rule028TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule028TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule028TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Hg1, H1, -, -, -, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H5, hp4.1⟩, ⟨⟨⟨hp1.1, H6⟩, mul_ne_zero (H2) (H1)⟩, mul_ne_zero (H2) (H1)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H6)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule028TwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule028TwoLinearPowersReduction.heads rubi01_01_01_02Rule028TwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule028TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule028TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_02Rule028TwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule028TwoLinearPowersReduction.heads rubi01_01_01_02Rule028TwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule028TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule028TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

/-- `rubi01_01_01_02Rule029TwoLinearPowersReduction` where the denominators of the result are not zero. -/
def rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate : CalculusRule := {rubi01_01_01_02Rule029TwoLinearPowersReduction with
  id := rubi01_01_01_02Rule029TwoLinearPowersReduction.id ++ "Nondegenerate"
  conditions := rubi01_01_01_02Rule029TwoLinearPowersReduction.conditions ++ [.ne (.app2 .add (.app2 .mul (.var "a") (.var "d"))
      (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))) (.int 0)]}

/-- The heads `rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate` uses, with their registered meanings. -/
noncomputable def rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.heads : List HeadSemantics := rubi01_01_01_02Rule029TwoLinearPowersReduction.heads

theorem rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.conditions rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.body
        rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.result rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate, rubi01_01_01_02Rule029TwoLinearPowersReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
    TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨Ho1, -, -, H1, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H4 (by linear_combination h)
  have hn3 : (b * c + -1 * a * d) * (m + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * (m + 1) = (-1) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : b * c + -1 * a * d ≠ 0 := fun h => hn2 (by linear_combination -h)
  have hn5 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.heads rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_02Rule029TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.heads rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate.heads, rubi01_01_01_02Rule029TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Rule029TwoLinearPowersReductionNondegenerate_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.conditions rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.body rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.result
        rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, Hg1, Ho1, -, -, -, H2, H3⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H4 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : b * (m + 1) ≠ 0 := by
    rw [show b * (m + 1) = b * (m + 1) by ring]
    exact mul_ne_zero (H2) (hn1)
  refine ⟨⟨hp1.1, hp4.1⟩, ⟨⟨⟨hp1.1, H5⟩, hn2⟩, hn2⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H5)
  have hn3 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule016TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.conditions rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.body rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.result
        rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, Hg1, H2, -, -, -, H3, H4, H5⟩ := hc
  obtain ⟨H6, H7⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.shift (v := c + d * x) (e := n + -1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := c + d * x) (e := n + -1 * 1) (r := P.pow (c + d * x) n * (c + d
      * x)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨H6, hp4.1⟩, ⟨⟨⟨hp1.1, H7⟩, mul_ne_zero (H3) (H2)⟩, mul_ne_zero (H3) (H2)⟩, ?_⟩
  have hx1 : c + d * x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : c + d * x = D1 at *
  generalize eD2 : m + n + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule019TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.conditions rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.body rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.result
        rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, -, -, H2, H3, H4⟩ := hc
  obtain ⟨H5, H6⟩ := hF
  have hp1 := L.shift (v := a + b * x) (e := m + 1) (r := P.pow (a + b * x) m * (a + b
      * x)) 1 1 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp2 := L.shift (v := c + d * x) (e := n + 1) (r := P.pow (c + d * x) n * (c + d
      * x)) 1 1 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp3 := L.shift (v := a + b * x) (e := m + 1 + -1) (r := P.pow (a + b * x) m) 1 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := c + d * x) (e := n + 1 + -1) (r := P.pow (c + d * x) n) 1 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hn1 : m + 1 ≠ 0 := fun h => O.combination _ _ _ _ 1 0 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : a * d - b * c ≠ 0 := fun h => H1 (by linear_combination -1 * h)
  have hn3 : (b * c + -1 * a * d) * (m + 1) ≠ 0 := by
    rw [show (b * c + -1 * a * d) * (m + 1) = (-1) * (m + 1) * (a * d - b * c) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (hn1)) (hn2)
  refine ⟨⟨hp1.1, H6⟩, ⟨⟨⟨hp1.1, hp2.1⟩, hn3⟩, hn3⟩, ?_⟩
  have hn4 : m + 1 ≠ 0 := fun h => hn1 (by linear_combination h)
  generalize P.pow (a + b * x) m = X1 at *
  generalize P.pow (c + d * x) n = X2 at *
  generalize eD1 : b * c + -1 * a * d = D1 at *
  generalize eD2 : m + 1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)⟩

theorem rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.heads rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction.heads], fun E _ =>
    rubi01_01_01_02Version4_16Rule020TwoLinearPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)⟩

end

end OSR.Rubi

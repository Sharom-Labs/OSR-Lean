module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules040To041
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.conditions rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.body rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.result rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    zpow_ofNat, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, H2, -, -, -, -, -, H3, H4, H5, H6, H7, H8, H9, H10⟩ := hc
  obtain ⟨⟨H11, H12⟩, ⟨H13, H14⟩, H15⟩ := hF
  exact ⟨⟨⟨H11, H12⟩, ⟨H11, H14⟩, H15⟩, rfl⟩

theorem rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting_holds_real : rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting_holds_complex : rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule040BinomialPowerTimesTrinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_03Rule041TwoBinomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule041TwoBinomialPowersRewriting.conditions rubi01_02_03_03Rule041TwoBinomialPowersRewriting.body rubi01_02_03_03Rule041TwoBinomialPowersRewriting.result rubi01_02_03_03Rule041TwoBinomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule041TwoBinomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "q" = q, env "a" = a, env "c" = c,
      env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, H1, -, -, -, -, -, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  exact ⟨⟨⟨H9, H10⟩, H11, H12⟩, rfl⟩

theorem rubi01_02_03_03Rule041TwoBinomialPowersRewriting_holds_real : rubi01_02_03_03Rule041TwoBinomialPowersRewriting.HoldsForAllExponents .real := rubi01_02_03_03Rule041TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule041TwoBinomialPowersRewriting_holds_complex : rubi01_02_03_03Rule041TwoBinomialPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule041TwoBinomialPowersRewriting_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

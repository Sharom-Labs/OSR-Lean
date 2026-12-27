module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_01.StatedRules002To010AndVersion4_16Rule001
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_02_04_01.ProofsRules002To010AndVersion4_16Rule001OfPowerOfXPowerSumByRewriting -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.1: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.conditions rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.body rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.result
        rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c, env "r" = r,
      env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨⟨⟨H1, H2⟩, H3⟩, H4⟩ := hF
  have hp1 := L.shift (v := (a + b + c) * P.pow x r) (e := p) (r := P.pow
      (a * P.pow x r + b * P.pow x r + c * P.pow x r) p) 1 0 H4 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H1, hp1.1⟩

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_real : rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.HoldsForAllExponents .real := rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_complex : rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_01Version4_16Rule001PowerOfXPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi

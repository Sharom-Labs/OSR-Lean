module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRules001To021
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.Rubi.Chapter01.Section01_02_04_02.ProofsRules001To021OfXPowerAndPowerOfXPowerSumByReduction -- shake: keep (proof discovery)
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.4.2: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.conditions rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.body rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.result rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "a" = a, env "q" = q, env "b" = b, env "n" = n, env "c" = c,
      env "r" = r, env "p" = p at *
  obtain ⟨rfl, rfl⟩ := hc
  obtain ⟨H1, ⟨⟨H2, H3⟩, H4⟩, H5⟩ := hF
  have hp1 := L.shift (v := (a + b + c) * P.pow x r) (e := p) (r := P.pow
      (a * P.pow x r + b * P.pow x r + c * P.pow x r) p) 1 0 H5 (by ring)
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨H1, H2, hp1.1⟩

theorem rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting_holds_real : rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.HoldsForAllExponents .real := rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting_holds_complex : rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_04_02Rule001XPowerTimesPowerOfXPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi

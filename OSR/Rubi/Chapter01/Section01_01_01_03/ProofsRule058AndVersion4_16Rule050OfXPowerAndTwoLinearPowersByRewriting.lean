module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
public import OSR.Toolkit.BasePowers
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules056To069AndVersion4_16Rule053 -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P)
    (Q : MulPowOneSubOneAddLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.result rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2, -⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hm1 : PowerHasValue P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.mul_pow_of_opposite_linears L S U hq1 hb1 hb2 H7 H8
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H9⟩

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_real : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .real := rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_complex : rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Rule058TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.complex .complex .complex .complex

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PositiveScaleLaws I P) (U : PowerDefinedOfPositiveScaleLaw I P)
    (Q : MulPowOneSubOneAddLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.conditions rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.body rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.result
        rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
      and_true, Bool.false_eq_true, false_and, false_or, Int.reduceLT, zpow_ofNat, Int.cast_zero,
      IsEmpty.forall_iff, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "c" = c, env "d" = d, env "n" = n,
      env "f" = f, env "p" = p at *
  obtain ⟨hq1, rfl, hb1, hb2⟩ := hc
  obtain ⟨⟨H2, H3⟩, H4⟩ := hF
  have hm1 : PowerHasValue P (a * c + b * d * x ^ 2) n (P.pow (a + b * x) n * P.pow (c + d * x) n) :=
      Q.mul_pow_of_opposite_linears L S U hq1 hb1 hb2 H2 H3
  have hp1 := L.shift (v := a * c + b * d * x ^ 2) (e := n) (r := P.pow (a + b * x) n * P.pow
      (c + d * x) n) 1 0 hm1.1 rfl
      (by push_cast; ring) (by rw [hm1.2] <;> simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, and_true]
  exact ⟨hp1.1, H4⟩

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_real : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .real :=
    rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.real .real .real .real

theorem rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_complex : rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi01_01_01_03Version4_16Rule050TwoLinearPowersTimesXPowerRewriting_holds_of_laws InterpretationLaws.complex .complex .complex .complex

end OSR.Rubi

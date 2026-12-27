module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules043To058WithExpansionsInTanOrCot
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #47: the exponent shifts use only integer offsets, not integer source exponents. -/
def rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction with
    id := "integration.rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "n")) (.int (-1))) (.int 0)] }

theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.body
        rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors,  rubi04_03_02_01Rule047TwoPowersOfLinearInTanReduction, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds, AllIntegrandsDefined,
      TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H6, H5, H8⟩ := hc
  obtain ⟨⟨H9, H10⟩, H11, H12⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 2)⁻¹) 1
      (-2) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 2 + -1) (r :=
      P.pow (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H12 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + -1 * 3) (r := P.pow
      (a + b * I.tan (e + f * x)) m * ((a + b * I.tan (e + f * x)) ^ 3)⁻¹) 1
      (-3) H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn4 : m + n + -1 * 1 ≠ 0 := by simpa using H8
  have hn2 := mul_ne_zero (mul_ne_zero H6 H5) hn4
  have hn3 := mul_ne_zero H6 hn4
  refine ⟨⟨⟨⟨H11, hp5.1⟩, H11, H12⟩, H11, H11⟩, ⟨⟨⟨⟨⟨H11, hp1.1⟩, H11, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H11 rfl⟩, ?_⟩
  have hx1 : a + b * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H10)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : m + n + -1 * 1 = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring


theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_03_02_01Rule047TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #48: the exponent shifts use only integer offsets, not integer source exponents. -/
def rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction with
    id := "integration.rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.body rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule048TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H2, H5, hn4⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))⁻¹) 1 (-1) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 1 + -1) (r := P.pow
      (c + d * I.tan (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp5 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + -1 * 2) (r := P.pow (c + d * I.tan
      (e + f * x)) n * ((c + d * I.tan (e + f * x)) ^ 2)⁻¹) 1 (-2) H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, and_true]
  have hn2 := mul_ne_zero (mul_ne_zero H5 hn4) H2
  have hn3 := mul_ne_zero hn4 H2
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, hp5.1⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  have hx1 : c + d * I.tan (e + f * x) ≠ 0 := (L.pow.ne_zero _ _ H11)
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : c + d * X1 = D1 at *
  generalize eD2 : m + 1 = D2 at *
  generalize eD3 : a ^ 2 + b ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring


theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_02_01Rule048TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #50: the exponent shifts use only integer offsets, not integer source exponents. -/
def rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction with
    id := "integration.rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
      .ne (.var "f") (.int 0),
      .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.body rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors, rubi04_03_02_01Rule050TwoPowersOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "m" = m, env "c" = c,
      env "d" = d, env "n" = n at *
  obtain ⟨H1, H2, H5, hn4⟩ := hc
  obtain ⟨⟨H8, H9⟩, H10, H11⟩ := hF
  have hp1 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1) (r := P.pow
      (a + b * I.tan (e + f * x)) m * (a + b * I.tan (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1) (r := P.pow (c + d * I.tan
      (e + f * x)) n * (c + d * I.tan (e + f * x))) 1 1 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp3 := L.shift (v := a + b * I.tan (e + f * x)) (e := m + 1 + -1) (r := P.pow
      (a + b * I.tan (e + f * x)) m) 1 0 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp4 := L.shift (v := c + d * I.tan (e + f * x)) (e := n + 1 + -1) (r := P.pow (c + d * I.tan
      (e + f * x)) n) 1 0 H11 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, and_true]
  have hn2 := mul_ne_zero (mul_ne_zero (mul_ne_zero H5 hn4) H2) H1
  have hn3 := mul_ne_zero (mul_ne_zero hn4 H2) H1
  refine ⟨⟨⟨⟨H10, hp1.1⟩, H10, H11⟩, H10, H10⟩, ⟨⟨⟨⟨⟨H10, hp1.1⟩, H10, hp2.1⟩, hn2⟩, hn3⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl, fun _ => FunctionHasDerivativeAt.tan L.fn H10 rfl⟩, ?_⟩
  generalize I.tan (e + f * x) = X1 at *
  generalize P.pow (a + b * X1) m = X2 at *
  generalize P.pow (c + d * X1) n = X3 at *
  generalize eD1 : m + 1 = D1 at *
  generalize eD2 : a ^ 2 + b ^ 2 = D2 at *
  generalize eD3 : b * c + -1 * a * d = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring


theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real


theorem rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_02_01Rule050TwoPowersOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


end OSR.Rubi

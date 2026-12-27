module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRule012PowerOfLinearInTanReduction
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRules006To011WithPowersOfLinearInTan
public import OSR.Rubi.Chapter04.Section04_03_01_01.ProofsRules013To015WithPowersOfLinearInTan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- #8: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors, rubi04_03_01_01Rule008PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨he1, hn1, hn2⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : n + -1 = w1 at *
  field_simp
  subst hw1 hz2
  clear hn1 hn2 hb20
  grind


theorem rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule008PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #9: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule009PowerOfLinearInTanReduction with
    id := "integration.rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.eq (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "n") (.int 0)] }

theorem rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors.conditions rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors.body rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors, rubi04_03_01_01Rule009PowerOfLinearInTanReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, H3, hn1⟩ := hc
  obtain ⟨H4, H5⟩ := hF
  have hx1 := L.pow.ne_zero _ _ H5
  have H1 : a ≠ 0 := by
    intro ha
    have hb : b = 0 := (pow_eq_zero_iff two_ne_zero).1 (by simpa [ha] using hq1)
    exact hx1 (by simp [ha, hb])
  have H2 : b ≠ 0 := by
    intro hb
    exact H1 ((pow_eq_zero_iff two_ne_zero).1 (by simpa [hb] using hq1))
  have hp1 := L.shift (v := a + b * I.tan (c + d * x)) (e := n + -1) (r := P.pow (a + b * I.tan
      (c + d * x)) n * (a + b * I.tan (c + d * x))⁻¹) 1 (-1) H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := a + b * I.tan (c + d * x)) (e := n + 1) (r := P.pow (a + b * I.tan
      (c + d * x)) n * (a + b * I.tan (c + d * x))) 1 1 H5 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn2 : 2 * b * d * n ≠ 0 := by
    rw [show 2 * b * d * n = 2 * b * d * n by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (H2)) (H3)) (hn1)
  refine ⟨⟨H4, hp2.1⟩, ⟨⟨⟨⟨H4, H5⟩, hn2⟩, mul_ne_zero (by norm_num) (H1)⟩,
      fun _ => FunctionHasDerivativeAt.tan L.fn H4 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.tan (c + d * x)) n * I.tan (c + d * x) ^ 2) / (2 * a *
      (a + b * I.tan (c + d * x)))) hq1 ?_
  generalize I.tan (c + d * x) = X1 at *
  generalize P.pow (a + b * X1) n = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring


theorem rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_03_01_01Rule009PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- #12: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int (-1))) (.int 0)] }

theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors, rubi04_03_01_01Rule012PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2n := hb2.mono fun x h => K.defined_add_neg_two h
  have hb2m := hb2.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2m.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add h1).congr_deriv ?_
  rw [K.pow_add_neg_one _ hb20, K.pow_add_neg_two _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw2 : n + -1 = w2 at *
  field_simp
  subst hw2 hz2
  clear hn2 hn3 hb20
  grind


theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule012PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


/-- #13: keep only written divisors and the identity used by the formula, if any. -/
def rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors : CalculusRule :=
  { rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate with
    id := "integration.rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors"
    conditions := [.ne (.var "d") (.int 0),
      .ne (.app2 .add (.var "n") (.int 1)) (.int 0),
      .ne (.app2 .add (.pow (.var "a") (.int 2)) (.pow (.var "b") (.int 2))) (.int 0)] }

theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (tand : ∀ a b t, I.tanDefined (a + b * t) →
      HasDerivAt (fun v => I.tan (a + b * v)) ((1 + I.tan (a + b * t) ^ 2) * b) t) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.conditions
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.body
      rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.result rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors, rubi04_03_01_01Rule013PowerOfLinearInTanReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hb1, hb2⟩ := hF
  obtain ⟨hn2, hn3, hn4⟩ := hcs
  have hb20 := K.ne_zero _ _ hb2.self_of_nhds
  have hb2p := hb2.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have ht := tand c d t hb1.self_of_nhds
  refine ((((K.hasDerivAt_comp_div (f := fun v => a + b * I.tan (c + d * v)) hb2p.self_of_nhds
    ((ht.const_mul _).const_add _)).const_mul _).mul_const _).add (h1.const_mul _)).congr_deriv ?_
  rw [K.pow_add_one _ hb20]
  generalize P.pow (a + b * I.tan (c + d * t)) n = V
  generalize I.tan (c + d * t) = tn at *
  generalize hz2 : a + b * tn = z2 at *
  generalize hw1 : a ^ 2 + b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz2
  clear hn2 hn3 hn4 hb20
  grind


theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors_holds_real : rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.hasDerivAt_real_fieldInterpretation_tan_linear


theorem rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors_holds_complex : rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_01_01Rule013PowerOfLinearInTanReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.hasDerivAt_complex_fieldInterpretation_tan_linear


end OSR.Rubi

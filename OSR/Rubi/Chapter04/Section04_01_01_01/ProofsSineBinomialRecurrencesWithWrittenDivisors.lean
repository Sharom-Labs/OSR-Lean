module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules019To026OfPowerOfLinearInSinByReduction
public import OSR.Rubi.Chapter04.Section04_01_01_01.ProofsRules034To036OfPowerOfLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.TrigReduction
import OSR.Toolkit.Trigonometric

@[expose] public section
noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule016PowerOfLinearInSinReduction with
  id := "integration.rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .mul (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1))) (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

private theorem rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.conditions rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.body rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_01_01Rule016PowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_01Rule016PowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  obtain ⟨hq1, _, H3, H4⟩ := hc
  have hp2 := L.shift (v := (a + b * I.sin (c + d * x))) (e := n + -1 * 1)
    (r := P.pow (a + b * I.sin (c + d * x)) n * (a + b * I.sin (c + d * x))⁻¹) 1 (-1) hF rfl
    (by push_cast; ring) (by simp)
  have hp3 := L.shift (v := (a + b * I.sin (c + d * x))) (e := n + -1 * 1 + -1)
    (r := P.pow (a + b * I.sin (c + d * x)) n * ((a + b * I.sin (c + d * x)) ^ 2)⁻¹) 1 (-2) hF rfl
    (by push_cast; ring) (by simp [zpow_neg])
  simp only [hp2.2, hp3.2, and_true]
  refine ⟨hp2.1, ⟨⟨hp2.1, mul_ne_zero (H3) (H4)⟩, H4⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (a + b * I.sin (c + d * x)) n * b ^ 2 * (2 * (n - 1 / 2) - 1))) / ((2 * (n - 1 / 2) + 1) * (a + b * I.sin
      (c + d * x)) ^ 2)) (L.fn.cos_sq_eq (c + d * x)) ?_
  refine eq_of_eq_add_mul_sub ((P.pow (a + b * I.sin (c + d * x)) n *
      (2)) / ((2 * (n - 1 / 2) + 1) * (a + b * I.sin (c + d * x)) ^ 2)) hq1 ?_
  have hx1 : a + b * I.sin (c + d * x) ≠ 0 := (L.pow.ne_zero _ _ hF)
  generalize I.sin (c + d * x) = X1 at *
  generalize P.pow (a + b * X1) n = X3 at *
  generalize I.cos (c + d * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule016PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.eq (.app2 .mul (.var "n") (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))))) (.int 0), .ne (.var "a") (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.int 1)) (.int 0)] }

private theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_01Rule019PowerOfLinearInSinReductionNondegenerate, rubi04_01_01_01Rule019PowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨he1, hg1, _, hn1, hOrder⟩ := hcs
  have hg2 : 2 * n + 1 ≠ 0 := by simpa using hOrder
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine ((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : 2 * n + 1 = w1 at *
  rcases he1 with rfl | he1
  · subst hw1 hz1
    field_simp
    ring
  · obtain rfl | rfl := sq_eq_sq_iff_eq_or_eq_neg.1 (add_neg_eq_zero.1 he1)
    · field_simp
      subst hw1 hz1
      clear hn1 hg1 hg2 hb10
      grind
    · field_simp
      subst hw1 hz1
      clear hn1 hg1 hg2 hb10
      grind

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule019PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.var "n") (.int 0)] }

private theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_01Rule026PowerOfLinearInSinReductionNondegenerate, rubi04_01_01_01Rule026PowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨-, hn2, hg1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1n := hb1.mono fun x h => K.defined_add_neg_two h
  have hb1m := hb1.mono fun x h => K.defined_add_neg_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1m.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_neg_one _ hb10, K.pow_add_neg_two _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  field_simp
  subst hw1 hz1
  clear hn2 hg1 hb10
  grind

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule026PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

/-- The recurrence at every order for which its written divisors are nonzero. -/
def rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors : CalculusRule := { rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate with
  id := "integration.rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors"
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0), .ne (.var "b") (.int 0), .ne (.var "d") (.int 0), .ne (.app2 .add (.var "n") (.int 1)) (.int 0)] }

private theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧ (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧
      ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.conditions
      rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.body
      rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.result rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors, rubi04_01_01_01Rule034PowerOfLinearInSinReductionNondegenerate, rubi04_01_01_01Rule034PowerOfLinearInSinReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  have hb1 := hF
  obtain ⟨hn1, -, hn2, hg1⟩ := hcs
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb1p := hb1.mono fun x h => K.defined_add_one h
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  have hs := Toolkit.hasDerivAt_fieldInterpretation_sin_linear trig c d t
  have hc := Toolkit.hasDerivAt_fieldInterpretation_cos_linear trig c d t
  refine (((((hc.const_mul _).mul (K.hasDerivAt_comp_div (f := fun v => a + b * I.sin (c + d * v))
    hb1p.self_of_nhds ((hs.const_mul _).const_add _))).mul_const _).neg).add
    (h1.const_mul _)).congr_deriv ?_
  try simp only [Pi.mul_apply]
  rw [K.pow_add_one _ hb10]
  generalize P.pow (a + b * I.sin (c + d * t)) n = U
  have hsc := trig.2.2 (c + d * t)
  generalize I.sin (c + d * t) = sn at *
  generalize I.cos (c + d * t) = cs at *
  generalize hz1 : a + b * sn = z1 at *
  clear trig
  generalize hw1 : a ^ 2 + -b ^ 2 = w1 at *
  generalize hw2 : n + 1 = w2 at *
  field_simp
  subst hw1 hw2 hz1
  clear hn1 hn2 hg1 hb10
  grind

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors_holds_real :
    rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_trig_derivatives

theorem rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors_holds_complex :
    rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_01_01_01Rule034PowerOfLinearInSinReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_trig_derivatives

end OSR.Rubi

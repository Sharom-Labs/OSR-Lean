module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules001To055
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules010To051AndUnreleasedRules047To050
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public noncomputable section

/-! # Inverse hyperbolic quadratic factors whose source powers supply the square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder : CalculusRule :=
  { rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
    id := "integration.rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:48"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
      .nint (.var "p")] }

def rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads : List HeadSemantics := []

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.conditions rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.body rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.result
        rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul
        (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
        (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x")))
        (.int 2))) (.int (-1))))))
    (C' := derivative% {rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, hp⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    (S _ _ hp d0').1
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g6
  have w1 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u1.trans h)
  have u2 := ic.root_sq _ g5
  have w2 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u2.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c2 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c1 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ - env "c" * ((1 + (env "c" * x))⁻¹
      + ((-1) + (env "c" * x))⁻¹) = 0 := by
    linear_combination -2 * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" * x))⁻¹ * ((-1) +
        (env "c" * x))⁻¹ * he - 2 * env "e" * x * (env "d" + (env "e" * x ^ 2))⁻¹ * (((-1) + (env
        "c" * x)) * ((-1) + (env "c" * x))⁻¹ * c1 + c2) + env "c" * (1 + (env "c" * x))⁻¹ * c2 +
        env "c" * ((-1) + (env "c" * x))⁻¹ * c1 + 2 * env "c" ^ 2 * x * (1 + (env "c" * x))⁻¹ *
        ((-1) + (env "c" * x))⁻¹ * c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) *
        (I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (((-1) *
        env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * env "c" * ((1 +
        (env "c" * x))⁻¹ + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env "c" * x)) 2 *
        I.root ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws (.realWithHeads E) (by exact PowAddHalfEqMulRootLaw.real) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder .complex :=
  .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws (.complexWithHeads E) (by exact PowAddHalfEqMulRootLaw.complex) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

def rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder : CalculusRule :=
  { rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
    id := "integration.rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:49"
    conditions := [.eq (.var "e1") (.app2 .mul (.var "c") (.var "d1")),
    .eq (.var "e2") (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "d2")),
      .nint (.var "p")] }

def rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads : List HeadSemantics := []

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.conditions rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.body rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.result
        rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x")))
        (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2))) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x")))
        (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int
        2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x")))
        (.int 2))) (.int (-1))))))
    (C' := derivative% {rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
          "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var
          "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hb hF hN hz ⊢
  obtain ⟨he1, he2, hp⟩ := hb
  have l0 : I.fnDefined .arccosh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := hc.eventually_sqrt_factors_defined_ne_zero ic (c := env "c") (hN.mono fun v hv => by tauto)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨g3, g4⟩ := g2
  have g7 := mul_ne_zero g3 g4
  have g8 := mul_ne_zero g4 g3
  obtain ⟨g5, g6⟩ := g1
  have z0 : -1 + (env "c" * x) ≠ 0 := fun h => pow_ne_zero 2 g3 ((ic.root_sq _ g5).trans h)
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccosh hc l0 z0 rfl
  have d0' : P.powDefined (env "d1" + (env "e1" * x)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d1" + (env "e1" * x)) 2 :=
    (S _ _ hp d0').1
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have d1' : P.powDefined (env "d2" + (env "e2" * x)) (env "p") := by tauto
  have w1 := L.pow.ne_zero _ _ d1'
  have j1 : I.rootDefined (env "d2" + (env "e2" * x)) 2 :=
    (S _ _ hp d1').1
  have q1 := ic.root_ne_zero j1 w1
  have u1 := ic.root_sq _ j1
  have u2 := ic.root_sq _ g6
  have w2 : (1 + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g4 (u2.trans h)
  have u3 := ic.root_sq _ g5
  have w3 : ((-1) + (env "c" * x)) ≠ 0 := fun h => pow_ne_zero 2 g3 (u3.trans h)
  have c1 : (env "d2" + (env "e2" * x)) * (env "d2" + (env "e2" * x))⁻¹ = 1 := mul_inv_cancel₀ w1
  have c3 : ((-1) + (env "c" * x)) * ((-1) + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w3
  have c2 : (1 + (env "c" * x)) * (1 + (env "c" * x))⁻¹ = 1 := mul_inv_cancel₀ w2
  have c0 : (env "d1" + (env "e1" * x)) * (env "d1" + (env "e1" * x))⁻¹ = 1 := mul_inv_cancel₀ w0
  have key : env "e1" * (env "d1" + (env "e1" * x))⁻¹ + env "e2" * (env "d2" + (env "e2" * x))⁻¹ -
      env "c" * ((1 + (env "c" * x))⁻¹ + ((-1) + (env "c" * x))⁻¹) = 0 := by
    have k1 : env "e1" * (env "d1" + (env "e1" * x))⁻¹ = env "c" * (1 + (env "c" * x))⁻¹ := by
      linear_combination (env "d1" + (env "e1" * x))⁻¹ * he1 - env "c" * env "d1" * (env "d1" +
          (env "e1" * x))⁻¹ * c2 + env "c" * (1 + (env "c" * x))⁻¹ * c0 - env "c" * (1 + (env "c"
          * x))⁻¹ * (env "d1" + (env "e1" * x))⁻¹ * x * he1
    have k2 : env "e2" * (env "d2" + (env "e2" * x))⁻¹ = env "c" * ((-1) + (env "c" * x))⁻¹ := by
      linear_combination (env "d2" + (env "e2" * x))⁻¹ * he2 + env "c" * env "d2" * (env "d2" +
          (env "e2" * x))⁻¹ * c3 + env "c" * ((-1) + (env "c" * x))⁻¹ * c1 - env "c" * ((-1) +
          (env "c" * x))⁻¹ * (env "d2" + (env "e2" * x))⁻¹ * x * he2
    linear_combination k1 + k2
  have qq : (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2) *
      (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2)⁻¹ = 1 :=
    mul_inv_cancel₀ (mul_ne_zero q0 q1)
  have q9 := mul_ne_zero q0 q1
  have key2 : ((I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) ^ 2)⁻¹ * (I.root
      (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2) = (I.root (1 + (env "c" * x)) 2 *
      I.root ((-1) + (env "c" * x)) 2)⁻¹ := by
    have := (mul_ne_zero g4 g3)
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 *
        I.root (env "d2" + (env "e2" * x)) 2) * (I.root (1 + (env "c" * x)) 2 * I.root ((-1) +
        (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (((-1) * env "b") * env "c") * (I.root (env "d1" + (env
        "e1" * x)) 2 * I.root (env "d2" + (env "e2" * x)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" *
        x))⁻¹ + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env "c" * x)) 2 *
        I.root ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws (.realWithHeads E) (by exact PowAddHalfEqMulRootLaw.real) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder .complex :=
  .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_holds_of_laws (.complexWithHeads E) (by exact PowAddHalfEqMulRootLaw.complex) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

def rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder : CalculusRule :=
  { rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting with
    id := "integration.rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.2 Inverse hyperbolic cosine/7.2.4 (f x)^m (d+e x^2)^p (a+b arccosh(c x))^n:41"
    conditions := [.nint (.var "p")] }

def rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.heads : List HeadSemantics := []

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) :
    ReductionHoldsForAllExponents I P "x" rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.conditions rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.body rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.result rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder, rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, OfNat.ofNat_ne_zero] at hc hF ⊢
  obtain ⟨⟨⟨hX, hU⟩, hV⟩, hA, hF⟩ := hF
  obtain ⟨hu, hu', hu_eq⟩ := S _ _ hc hU
  obtain ⟨hv, hv', hv_eq⟩ := S _ _ hc hV
  have hu0 : I.root (env "d1" + env "e1" * x) 2 ≠ 0 := fun h =>
    L.pow.ne_zero _ _ hU (by rw [← L.root_sq _ hu, h]; simp)
  have hv0 : I.root (env "d2" + env "e2" * x) 2 ≠ 0 := fun h =>
    L.pow.ne_zero _ _ hV (by rw [← L.root_sq _ hv, h]; simp)
  refine ⟨by grind, ?_⟩
  rw [hu_eq, hv_eq]
  calc
    _ = (I.root (env "d1" + env "e1" * x) 2 * I.root (env "d2" + env "e2" * x) 2)⁻¹ *
        (I.root (env "d1" + env "e1" * x) 2 * I.root (env "d2" + env "e2" * x) 2) *
        (P.pow (env "f" * x) (env "m") * P.pow (env "d1" + env "e1" * x) (env "p") *
          P.pow (env "d2" + env "e2" * x) (env "p") *
          P.pow (env "a" + env "b" * I.fn .arccosh (env "c" * x)) (env "n")) := by ring
    _ = _ := by rw [inv_mul_cancel₀ (mul_ne_zero hu0 hv0), one_mul]

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.heads rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_holds_of_laws (.realWithHeads E) (by exact PowAddHalfEqMulRootLaw.real)⟩

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.heads rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder .complex :=
  .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_holds_of_laws (.complexWithHeads E) (by exact PowAddHalfEqMulRootLaw.complex)⟩

/-- Positive source bases and the noninteger quadratic order `1/3` at `x=2`. -/
def rootArccoshOrderSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" then 1/3 else if s = "d2" then -1 else if s = "d" then -1 else if s = "b" then 0 else 1

private theorem arccosh_sample_order_not_int (j : ℤ) : (1/3 : ℝ) ≠ j := by
  intro h
  have h₁ : (0 : ℝ) < j := by rw [← h]; norm_num
  have h₂ : (j : ℝ) < 1 := by rw [← h]; norm_num
  have h₃ : 0 < j := by exact_mod_cast h₁
  have h₄ : j < 1 := by exact_mod_cast h₂
  omega

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_instance_real :
    let R := rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder
    let env : String → ℝ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    exact h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder_instance_complex :
    let R := rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder
    let env : String → ℂ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    simpa [Complex.div_re] using congrArg Complex.re h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_instance_real :
    let R := rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder
    let env : String → ℝ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    exact h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder_instance_complex :
    let R := rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder
    let env : String → ℂ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByPartsAtAnyNonintegerOrder, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    simpa [Complex.div_re] using congrArg Complex.re h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_instance_real :
    let R := rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder
    let env : String → ℝ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder, rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    exact h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder_instance_complex :
    let R := rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder
    let env : String → ℂ := rootArccoshOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 2) R.body := by
  simp only [rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewritingAtAnyNonintegerOrder, rubi07_02_04Rule048XPowerTimesTwoLinearPowersTimesPowerOfLinearInArccoshRewriting, rootArccoshOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arccosh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    simpa [Complex.div_re] using congrArg Complex.re h
  · norm_num [rootArccoshOrderSample, Complex.mem_slitPlane_iff]

end OSR.Rubi

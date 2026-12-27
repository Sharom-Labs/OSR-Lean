module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules010To051AndUnreleasedRules047To050
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.2.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.conditions rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.body rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.result rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul
        (.var "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var
        "c") (.var "x"))) (.int 2))) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2 .add
        (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .mul
        (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2
        .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))))
    (C' := derivative% {rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2
          .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
          (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int
          2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
          (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one,
    IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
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
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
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
    | linear_combination (env "b" * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root
        (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x)) 2)⁻¹ * 2⁻¹ * key - (env "b" * env
        "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" * x))⁻¹
        + ((-1) + (env "c" * x))⁻¹)) * key2
    | (linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" * x)) 2 * I.root
        ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule011XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.conditions rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.body rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.result
        rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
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
    (C' := derivative% {rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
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
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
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

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule048XPowerTimesQuadraticBinomialPowerTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.body rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.result rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
        "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x")))
        (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c")
        (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var
        "x"))) (.int 2))) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2 .root
        (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2 .root (.app2
        .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.pow (.app2 .mul (.app2
        .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int 2)) (.app2 .root
        (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2))) (.int (-1))))))
    (C' := derivative% {rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.app2
          .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var "x"))) (.int 2)) (.app2
          .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var "x"))) (.int 2))) (.pow
          (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int
          2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c") (.var "x"))) (.int 2)))
          (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one, IsDifferentiableTerm,
    Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hb hF hN hz ⊢
  obtain ⟨he1, he2, ⟨-, k, hk⟩, -⟩ := hb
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
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have d1' : P.powDefined (env "d2" + (env "e2" * x)) (env "p") := by tauto
  have w1 := L.pow.ne_zero _ _ d1'
  have j1 : I.rootDefined (env "d2" + (env "e2" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d1' (by push_cast; linear_combination hk)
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
    | linear_combination (env "b" * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 * I.root (env
        "d2" + (env "e2" * x)) 2) * (I.root (1 + (env "c" * x)) 2 * I.root ((-1) + (env "c" * x))
        2)⁻¹ * 2⁻¹ * key - (env "b" * env "c") * (I.root (env "d1" + (env "e1" * x)) 2 * I.root
        (env "d2" + (env "e2" * x)) 2) * (2⁻¹ * env "c" * ((1 + (env "c" * x))⁻¹ + ((-1) + (env
        "c" * x))⁻¹)) * key2
    | (linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" * x)) 2 * I.root
        ((-1) + (env "c" * x)) 2)⁻¹ * y * qq)

theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads
      E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04Rule012XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc : ArccoshDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.conditions rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.body rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.result
        rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccosh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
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
    (C' := derivative% {rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .mul (.app2 .root (.app2 .add (.var "d1") (.app2 .mul (.var "e1") (.var
          "x"))) (.int 2)) (.app2 .root (.app2 .add (.var "d2") (.app2 .mul (.var "e2") (.var
          "x"))) (.int 2))) (.pow (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.var
          "c") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.int (-1)) (.app2 .mul (.var "c")
          (.var "x"))) (.int 2))) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    or_true] at hb hF hN hz ⊢
  obtain ⟨he1, he2, ⟨-, k, hk⟩, -⟩ := hb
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
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have d1' : P.powDefined (env "d2" + (env "e2" * x)) (env "p") := by tauto
  have w1 := L.pow.ne_zero _ _ d1'
  have j1 : I.rootDefined (env "d2" + (env "e2" * x)) 2 :=
    L.root_of_half _ _ (k + 1) d1' (by push_cast; linear_combination hk)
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

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)⟩

theorem rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts.heads], fun E _ => rubi07_02_04UnreleasedRule049XPowerTimesTwoLinearPowersTimesLinearInArccoshByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi

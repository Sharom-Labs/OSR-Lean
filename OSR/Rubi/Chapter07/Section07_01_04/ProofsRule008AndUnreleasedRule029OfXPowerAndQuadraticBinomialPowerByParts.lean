module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs by parts (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.result rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
        (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I2"))))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2 .add
        (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2
        .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int
        2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2
          .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
          (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var
          "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (-1) (.inr ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, mul_one,
    IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (env "c" ^ 2 * x ^ 2)) * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + -(env "c" ^ 2) * (1 + (env "c" ^ 2 * x ^
      2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * he - env
        "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 + env "c" ^ 2 * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ *
        c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" ^ 2 * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (env "c" ^ 2 * x ^ 2))
      2) = (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (env "b" * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root
        (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ * x * key - (env "b" * env "c") * (I.root (env "d" + (env
        "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * (1 * env "c" ^ 2 * (2 * x))) *
        key2
    | (simp only [e0]; linear_combination (-1) * (env "b" * env "c") * (I.root (1 + (env "c" ^ 2 *
        x ^ 2)) 2)⁻¹ * y * qq)

theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04Rule008XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.conditions rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.body rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.result
        rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
        (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
        (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2))
        (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
          (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, ⟨-, k, hk⟩, -⟩ := hb
  have l0 : I.fnDefined .arcsinh (env "c" * x) := by tauto
  obtain ⟨g1, g2⟩ := ic.eventually_sqrt_radicand_defined_ne_zero (u := fun w => env "c" * w) (r := fun w => (1 + (env "c" ^ 2
      * w ^ 2)))
    (hN.mono fun v hv => by tauto) (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsinh ic l0 rfl
  have e0 : 1 + (env "c" * x) ^ 2 = (1 + (env "c" ^ 2 * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := by tauto
  have w0 := L.pow.ne_zero _ _ d0'
  have j0 : I.rootDefined (env "d" + (env "e" * x ^ 2)) 2 :=
    L.root_of_half _ _ (k + 1) d0' (by push_cast; linear_combination hk)
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (env "c" ^ 2 * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (env "c" ^ 2 * x ^ 2)) * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + -(env "c" ^ 2) * (1 + (env "c" ^ 2 * x ^
      2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * he - env
        "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 + env "c" ^ 2 * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ *
        c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (env "c" ^ 2 * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (env "c" ^ 2 * x ^ 2))
      2) = (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) *
        (I.root (1 + (env "c" ^ 2 * x ^ 2)) 2)⁻¹ * x * key - (((-1) * env "b") * env "c") *
        (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (env "c" ^ 2 * x ^ 2))⁻¹ * (1 * env
        "c" ^ 2 * (2 * x))) * key2
    | (simp only [e0]; linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (env
        "c" ^ 2 * x ^ 2)) 2)⁻¹ * y * qq)

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.realWithHeads E)
      (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts.heads], fun E _ => rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts_holds_of_laws (.complexWithHeads E)
      (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

end

end OSR.Rubi

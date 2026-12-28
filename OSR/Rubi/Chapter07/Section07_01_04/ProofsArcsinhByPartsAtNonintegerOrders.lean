module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
public import OSR.Toolkit.HalfShift
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SharedIntegrals

@[expose] public noncomputable section

/-! # Inverse hyperbolic quadratic factors whose source powers supply the square roots -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder : CalculusRule :=
  { rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts with
    id := "integration.rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder"
    legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:29"
    conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
      .nint (.var "p")] }

def rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.heads : List HeadSemantics := []

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (S : PowAddHalfEqMulRootLaw I P) (ic : InverseFunctionDerivativeLaws I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.conditions rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.body rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.result
        rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.integrals := by
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh
      (.app2 .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder with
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
    (C' := derivative% {rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c")
          (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  simp only [rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF hN hz ⊢
  obtain ⟨he, hp⟩ := hb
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
    (S _ _ hp d0').1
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

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.heads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_holds_of_laws (.realWithHeads E) (by exact PowAddHalfEqMulRootLaw.real) (InverseFunctionDerivativeLaws.real_with_heads E)⟩

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.heads rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder .complex :=
  .of_off_all_cuts (by decide) <| ⟨by simp [AllHeadsHaveMeaning, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder.heads], fun E _ =>
    rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_holds_of_laws (.complexWithHeads E) (by exact PowAddHalfEqMulRootLaw.complex) (InverseFunctionDerivativeLaws.complex_with_heads E)⟩

/-- Positive source bases and the noninteger quadratic order `1/3` at `x=2`. -/
def rootArcsinhOrderSample {K : Type} [Field K] (s : String) : K :=
  if s = "p" then 1/3 else if s = "d2" then -1 else if s = "d" then 1 else if s = "b" then 0 else 1

private theorem arcsinh_sample_order_not_int (j : ℤ) : (1/3 : ℝ) ≠ j := by
  intro h
  have h₁ : (0 : ℝ) < j := by rw [← h]; norm_num
  have h₂ : (j : ℝ) < 1 := by rw [← h]; norm_num
  have h₃ : 0 < j := by exact_mod_cast h₁
  have h₄ : j < 1 := by exact_mod_cast h₂
  omega

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_instance_real :
    let R := rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder
    let env : String → ℝ := rootArcsinhOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 2) R.body := by
  simp only [rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, rootArcsinhOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.real, PowerExtension.real,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arcsinh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    exact h
  · norm_num [rootArcsinhOrderSample, Complex.mem_slitPlane_iff]

theorem rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder_instance_complex :
    let R := rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder
    let env : String → ℂ := rootArcsinhOrderSample
    (∀ c ∈ R.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 2) R.body := by
  simp only [rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByPartsAtAnyNonintegerOrder, rubi07_01_04UnreleasedRule029XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinhByParts, rootArcsinhOrderSample, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
    List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and,
    Function.update_self, Function.update_of_ne, String.reduceEq, ite_true, ite_false, not_false_eq_true,
    Int.cast_ofNat, Int.cast_zero, Int.cast_one, Expr.closed]
  norm_num [Complex.mem_slitPlane_iff]
  refine ⟨fun j hj => arcsinh_sample_order_not_int j ?_, ?_⟩
  · have h := (intValue?_eq_some_iff _ _).1 hj
    simpa [Complex.div_re] using congrArg Complex.re h
  · norm_num [rootArcsinhOrderSample, Complex.mem_slitPlane_iff]

end OSR.Rubi

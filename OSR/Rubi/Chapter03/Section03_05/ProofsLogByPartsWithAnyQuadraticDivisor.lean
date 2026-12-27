module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules020To040AndUnreleasedRules041To043
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.ReductionDerivative
import OSR.FractionalPower.LiteralPowers
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Logarithmic integration by parts with any defined quadratic divisor -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The logarithmic factor must be differentiable where the integrand is
defined; no coefficient of the divisor is required to be nonzero individually. -/
def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor : CalculusRule := {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
  id := "integration.rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:40"
  conditions := [.pred ⟨"osr1", "differentiable"⟩ "x" (.args [(.app2 .add
      (.app1 .ln (.fn "u" (.args [(.var "x")]))) (.app2 .mul (.int 0) (.app2 .mul (.int 1) (.pow
      (.app2 .add (.app2 .add (.var "Qx0") (.app2 .mul (.var "Qx1") (.var "x"))) (.app2 .mul (.var
      "Qx2") (.pow (.var "x") (.int 2)))) (.int (-1))))))]) (.args [])]}

noncomputable def rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads : List HeadSemantics := [OSR.Heads.derivative,
    OSR.Heads.differentiable]

theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (lc : LogDerivativeLaws I)
    (hi : HasDifferentiableInverseOn I.ln I.lnDefined)
    (rd : DerivativeHeadHasItsMeaning I) (dd : DifferentiableHeadHasItsMeaning I) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.conditions rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.body
        rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.result rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.integrals := by
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.fn "u" (.args [(.var "x")]))))
    (V' := derivative% {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
      result := (.app1 .ln (.fn "u" (.args [(.var "x")])))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.var "I2")))
    (T' := derivative% {rubi03_05Rule035LogOfFunctionOverQuadraticByParts with
      result := (.app2 .mul (.int (-1)) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inr rfl) rfl rfl (by decide) fun env hc x hF hN y z hz => ?_
  simp only [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor, rubi03_05Rule035LogOfFunctionOverQuadraticByParts, List.cons_append, List.nil_append, AllConditionsHold, ConditionHolds,
      ConditionHoldsWithPowers, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, one_mul, mul_one, add_zero, IsEmpty.forall_iff, IsDifferentiableTerm, evalWithPowers,
    evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true, false_or, true_or,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents L.pow] at hc hF hN hz ⊢
  have hN' : ∀ᶠ v in 𝓝 x, I.ext.fnDefined "u" [v] ∧ I.lnDefined (I.ext.fn "u" [v]) :=
    hN.mono fun v hv => by tauto
  obtain ⟨k1, k2⟩ := rd.derivative_head_defined_and_eq_at_inner hi hN' ((((dd _).1 hc.2 x (hN.mono fun v hv => by
    have e2 : I.toInt? (2 : 𝕜) = some 2 := (I.toInt?_eq (2 : 𝕜) 2).2 (by simp)
    have e1 : I.toInt? (-1 : 𝕜) = some (-1) := (I.toInt?_eq (-1 : 𝕜) (-1)).2 (by simp)
    have p2 : ∀ u : 𝕜, P.pow u 2 = u ^ 2 := L.pow.pow_two
    simp [e1, e2]
    tauto))).congr_of_eventuallyEq (.of_forall fun v => by simp))
  have hf : I.lnDefined (I.ext.fn "u" [x]) := by tauto
  have h0 := lc.ln_ne _ hf
  obtain ⟨s, o⟩ := FunctionHasDerivativeAt.ln lc hf rfl
  have k3 := k1.1
  have k4 := k1.2
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | tauto
    | ring1

theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads
    rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads, Heads.derivative, Heads.differentiable], fun E
      hE =>
    rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor_holds_of_laws (.realWithHeads E) (LogDerivativeLaws.real_with_heads E)  (.ln_real E)
      (derivativeHeadHasItsMeaning_real (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads]) hE)
      (differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads]) hE)⟩

def monomialDivisorSample : String → ℝ
  | "Qx2" => 1
  | _ => 0

/-- The integrand `log 2 / x²` is accepted by the variant, at `x = 2`. -/
theorem rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor_instance :
    ∃ E : HeadInterpretation ℝ, E.Admits HeadSemantics.real rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads ∧
      (∀ c ∈ rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) monomialDivisorSample c) ∧
      DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update monomialDivisorSample "x" 2) rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.body ∧
      ¬ (∀ c ∈ rubi03_05Rule035LogOfFunctionOverQuadraticByParts.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
          (PowerExtension.realWithHeads E) monomialDivisorSample c) := by
  obtain ⟨E₀, h₀⟩ := exists_admits_of_allHeadsHaveMeaning _ rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads
    (rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor_holds_real.1)
  let E : HeadInterpretation ℝ := { E₀ with fn := fun _ _ => 2, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.real rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads := by
    intro h hh m hm
    have h0 := h₀ h hh m hm
    cases m <;> exact h0
  let K := PowerDerivativeLaws.realWithHeads E
  have dd := differentiableHeadHasItsMeaning_real (by simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor.heads]) hE
  refine ⟨E, hE, ?_, ?_, ?_⟩
  · simp [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers,
      monomialDivisorSample, K.pow_two, K.pow_neg_one, Function.update, dd]
    constructor
    · exact ⟨2, ⟨trivial, by norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, E]⟩, Or.inl (by norm_num)⟩
    · apply (dd _).2
      intro v _
      exact differentiableAt_const (c := Real.log 2) (x := v)

  · norm_num [rubi03_05Rule035LogOfFunctionOverQuadraticByPartsAnyDivisor, rubi03_05Rule035LogOfFunctionOverQuadraticByParts, DefinedWithPowers,
      evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, monomialDivisorSample,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, E, K.pow_two, K.pow_neg_one]
  · norm_num [rubi03_05Rule035LogOfFunctionOverQuadraticByParts, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, monomialDivisorSample]

end OSR.Rubi

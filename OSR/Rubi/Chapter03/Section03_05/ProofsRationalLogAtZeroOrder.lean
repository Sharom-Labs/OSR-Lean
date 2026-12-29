module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction

@[expose] public noncomputable section

/-! # By-parts logarithmic reductions with a zero internal exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem pow_zero_order (K : PowerDerivativeLaws I P) (u : 𝕜) : P.pow u 0 = 1 := by
  simpa using K.pow_int u 0

/-- With zero internal order the written logarithm is constant, even on the principal cut. -/
def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder : CalculusRule := { rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := "integration.rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .eq (.var "p") (.int 0)] }

def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads : List HeadSemantics := rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads

private theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.conditions rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.body rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.result rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, hp0⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      tauto, ?_⟩⟩
  subst p
  simp only [pow_zero_order K, mul_one, mul_zero, neg_zero, add_zero, zero_mul]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (P.pow (a + b * I.ln c) n)

theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_complex :
    rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.HoldsForAllExponentsWithHeads rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- With zero internal order the written logarithm is constant, even on the principal cut. -/
def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder : CalculusRule := { rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := "integration.rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6"
  conditions := [.ne (.var "m") (.int (-1)),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .eq (.var "p") (.int 0)] }

def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads : List HeadSemantics := rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads

private theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.conditions rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.body rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.result rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨m1, ⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0, hp0⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.2.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.2.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.2.1.1.1.1, w.2.1.1.1.2.1, q0 v w.2.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.2.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.2.1.1.1.1, w.2.1.1.1.2.1, q0 t w.2.1.1.1.2.2⟩
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
  have shift' : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) (m + 1) := fun v h => by
    simpa using K.shift_defined _ _ 1 h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2.2
      have h3 := shift' v w.1
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := shift' v w.1
      tauto, ?_⟩⟩
  subst p
  simp only [pow_zero_order K, mul_one, mul_zero, neg_zero, add_zero, zero_mul]
  have hA := (Section03_05.hasDerivAt_linear_power_add_one K w.1).mul_const (P.pow (a + b * I.ln c) n)
  refine (hA.mul_const (e * (m + 1))⁻¹).congr_deriv ?_
  field_simp

theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_complex :
    rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.HoldsForAllExponentsWithHeads rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- With zero internal order the written logarithm is constant, even on the principal cut. -/
def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder : CalculusRule := { rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts with
  id := "integration.rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .eq (.var "n") (.int 0)] }

def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.heads : List HeadSemantics := rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads

private theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder_holds_of_laws [CharZero 𝕜] (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.conditions rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.body rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.result rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.integrals := by
  intro env hcs t hF
  simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, hp0⟩ := hcs
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · filter_upwards [hF, key] with v w z
    tauto
  subst n
  simp only [pow_zero_order K, mul_one, mul_zero, neg_zero, add_zero, zero_mul] at h1 ⊢
  simpa only [mul_comm] using h1.mul_const (I.ln c)

theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder_holds_complex :
    rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, Heads.isPolynomial, Heads.derivative], fun E hE =>
    rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) _ rfl [f] [])⟩

/-- Only the written affine logarithm varies at zero internal order. -/
def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder : CalculusRule := { rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction with
  id := "integration.rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  offCutComplex := [.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .eq (.var "p") (.int 0)] }

def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.heads : List HeadSemantics := rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads

theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder_holds_complex :
    rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.HoldsForAllExponentsWithHeads rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads, Heads.isPolynomial, Heads.derivative])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hs => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads]) hE
  have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
    fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads]) _ rfl [f] []
  have hF := hs.mono fun _ h => h.1
  have hD : ∀ᶠ v in 𝓝 t, env "d" + env "e" * v ∈ Complex.slitPlane := hs.mono fun v h => by
    have h' := (h.2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder])).2
    simpa [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction,
      evalWithPowers, Function.update] using h'
  simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
  DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0, hp0⟩ := hcs
  have q0 : ∀ v, (¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 ∨ (PowerExtension.complexWithHeads E).powDefined ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v]) (-1)) → ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] = 0 ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
        DifferentiableAt ℂ (fun v => ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
  have shift : ∀ v, (PowerExtension.complexWithHeads E).powDefined v n → (PowerExtension.complexWithHeads E).powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have y0 : ∀ v, (¬d + e * v = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.1.2
      have h3 := y0 v w.2
      exact ⟨⟨⟨h3, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := y0 v w.2
      exact ⟨⟨h3, w.1⟩, .inl e0⟩, ?_⟩⟩
  subst p
  simp only [pow_zero_order K, mul_one, mul_zero, neg_zero, add_zero, zero_mul]
  have hL := (Complex.hasDerivAt_log hD.self_of_nhds).comp t (((hasDerivAt_id' t).const_mul e).const_add d)
  have hv := (hL.mul_const ((PowerExtension.complexWithHeads E).pow (a + b * Complex.log c) n)).mul_const e⁻¹
  refine hv.congr_deriv ?_
  field_simp
  all_goals first | rfl | exact mul_comm _ ((d + e * t)⁻¹)

private def zeroOrderLogHeadInterpretation : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private noncomputable def zeroOrderLogEnv (name : String) : ℂ :=
  if name = "p" ∨ name = "n" then 0
  else if name = "c" then -1 else 1

/-- The four formulas have defined sources at `x = 1`, with constant negative log argument `−1`. -/
example :
    let E := zeroOrderLogHeadInterpretation
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    ∀ r ∈ [
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder],
      AllConditionsHold I P zeroOrderLogEnv r.conditions ∧
      TermIsDefined I P zeroOrderLogEnv r.body := by
  have hlog : (1 : ℂ) + Complex.log (-1) ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.log_neg_one] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    norm_num [zeroOrderLogEnv, zeroOrderLogHeadInterpretation,
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtZeroOrder,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtZeroOrder,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtZeroOrder,
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction,
      AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, Expr.args,
      DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers,
      evalBodiesAsFunctions, evalBodies, HeadInterpretation.ofList, Heads.isPolynomialMeaning,
      Heads.IsPolynomialFunction, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_one, Complex.cpow_zero,
      intValue?_eq_some_iff, hlog]
  all_goals repeat' apply And.intro
  all_goals first | exact .inr ⟨0, by simp⟩ | exact ⟨1, by simp⟩

/-- The written logarithm is stationary when its exponent is zero or its quadratic is constant. -/
def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder : CalculusRule := { rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts with
  id := "integration.rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:36"
  conditions := [.or (.eq (.var "n") (.int 0)) (.eq (.var "Px1") (.int 0)),
    .or (.eq (.var "n") (.int 0)) (.eq (.var "Px2") (.int 0))] }

def rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.heads : List HeadSemantics := []

private theorem stationary_quadratic_log_holds [CharZero 𝕜] (K : PowerDerivativeLaws I P) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.conditions
      rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.body rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.result rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.integrals := by
  intro env hc t hF
  simp [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two,
    -eventually_and, -mul_inv_rev] at hc hF ⊢
  generalize env "c" = c, env "n" = n, env "Px0" = Px0, env "Px1" = Px1, env "Px2" = Px2,
    env "Qx0" = Qx0, env "Qx1" = Qx1, env "Qx2" = Qx2 at *
  have hs : n = 0 ∨ (Px1 = 0 ∧ Px2 = 0) := by tauto
  let q := fun v : 𝕜 => Px0 + Px1 * v + Px2 * v ^ 2
  have hlog : HasDerivAt (fun v => I.ln (c * P.pow (q v) n)) 0 t := by
    rcases hs with hn | ⟨hb, hd⟩
    · subst n
      simpa [pow_zero_order K] using hasDerivAt_const t (I.ln c)
    · subst Px1 Px2
      simpa [q] using hasDerivAt_const t (I.ln (c * P.pow Px0 n))
  have hmul : n * (Px1 + Px2 * (2 * t)) = 0 := by
    rcases hs with hn | ⟨hb, hd⟩ <;> simp [*]
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · exact hF.mono fun v w => .inl (K.ne_zero _ _ w.1.1)
  refine ((h1.fun_mul hlog).fun_add (h2.const_mul n).fun_neg).congr_deriv ?_
  rw [mul_zero, add_zero]
  change (Qx0 + Qx1 * t + Qx2 * t ^ 2)⁻¹ * I.ln (c * P.pow (q t) n) +
    -(n * (Φ "I1" t * (Px1 + Px2 * (2 * t)) * (q t)⁻¹)) =
    I.ln (c * P.pow (q t) n) * (Qx0 + Qx1 * t + Qx2 * t ^ 2)⁻¹
  linear_combination -(Φ "I1" t * (q t)⁻¹) * hmul

theorem rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder_holds_complex :
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.HoldsForAllExponentsWithHeads rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.heads],
    fun E _ => stationary_quadratic_log_holds ((InterpretationLaws.complexWithHeads E).pow)⟩

private noncomputable def constantQuadraticLogEnv (name : String) : ℂ :=
  if name = "Px1" ∨ name = "Px2" then 0
  else if name = "c" then -1 else 1

/-- A nonzero order at a constant negative logarithm argument lies on the stationary chart. -/
example :
    let E := (HeadInterpretation.ofList [] : HeadInterpretation ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P constantQuadraticLogEnv rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.conditions ∧
      TermIsDefined I P constantQuadraticLogEnv rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder.body := by
  norm_num [rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByPartsAtStationaryOrder,
    rubi03_05Rule010LogOfQuadraticPowerOverQuadraticByParts, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, constantQuadraticLogEnv, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_one, Complex.cpow_natCast, intValue?_eq_some_iff, Complex.mem_slitPlane_iff]

end OSR.Rubi

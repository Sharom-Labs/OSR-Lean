module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LogAbs
import OSR.Toolkit.PolynomialDerivative
import OSR.Toolkit.PolynomialFactors

@[expose] public section
noncomputable section

/-! # The logarithmic primitive for a polynomial proportional to the denominator's derivative -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Over ℝ the logarithm of the absolute value gives the primitive on both signs. -/
def rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm : CalculusRule := {rubi01_04_01Rule024PolynomialOverPolynomialClosedForm with
  id := "integration.rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm"
  result := (.app2 .mul (.app2 .mul (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Pp" (.args [(.var "x")]))]) (.args []))])) (.app1 .ln (.app1 .abs (.app2 .mul (.fn "k" (.args [(.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))])) (.fn "Qq" (.args [(.var "x")])))))) (.pow (.app2 .mul (.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [])) (.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))) (.int (-1))))}

noncomputable def rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads : List HeadSemantics := rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads

/-- Over ℂ retain the principal logarithm and leave out its branch cut. -/
def rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts : CalculusRule := {rubi01_04_01Rule024PolynomialOverPolynomialClosedForm with
  id := "integration.rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.fn "k" (.args [(.bind ⟨"rubi1", "Coeff"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args [(.bind ⟨"rubi1", "Expon"⟩ "x" (.args [(.fn "Qq" (.args [(.var "x")]))]) (.args []))]))])) (.fn "Qq" (.args [(.var "x")])))]}

noncomputable def rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads

/-- The leading coefficient read by `Coeff[f, Expon[f]]`. -/
private theorem polynomial_leading_coefficient {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] {E : HeadInterpretation 𝕜}
    (hC : E.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : E.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning)
    {f : PartialFunction 𝕜} (hf : Heads.IsPolynomialFunction f) :
    E.bindDefined Heads.polynomialCoefficient.sym [f] [E.bind Heads.polynomialDegree.sym [f.val] []] ∧
    E.bind Heads.polynomialCoefficient.sym [f.val] [E.bind Heads.polynomialDegree.sym [f.val] []] =
      (Heads.polynomialOfFunction f.val).leadingCoeff := by
  rw [exponent_head_eq_natDegree hX]
  exact coefficient_head_eq_polynomial_coeff hC hf _ rfl

theorem rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm .real := by
  refine ⟨by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], ?_⟩
  intro E hE env hc t hF
  have K := (InterpretationLaws.realWithHeads E).pow
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
    evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
    String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
    zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const,
    K.pow_neg_one, ln_defined_abs_real, ln_abs_real, abs_defined_real, true_implies] at hc hF ⊢
  obtain ⟨⟨hpSome, hpQ⟩, ⟨hqSome, hqQ⟩, ⟨⟨_, hdP⟩, ⟨_, hdQ⟩, hdeg⟩, ⟨_, hid⟩, ⟨hkd, hk⟩, _⟩ := hc
  let I := FieldInterpretation.real.withHeadInterpretation E
  let F : PartialFunction ℝ := ⟨fun v => I.ext.fn "Pp" [v], fun v => I.ext.fnDefined "Pp" [v]⟩
  let G : PartialFunction ℝ := ⟨fun v => I.ext.fn "Qq" [v], fun v => I.ext.fnDefined "Qq" [v]⟩
  have hP := hE Heads.isPolynomial (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hC := hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hD := hE Heads.derivative (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hI := hE Heads.identicallyEqual (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAbsoluteValueForm.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hFQ : Heads.IsPolynomialFunction F := (hP _ _).1 hpQ
  have hGQ : Heads.IsPolynomialFunction G := (hP _ _).1 hqQ
  obtain ⟨hpc, _⟩ := polynomial_leading_coefficient hC hX hFQ
  obtain ⟨hqc, hqcval⟩ := polynomial_leading_coefficient hC hX hGQ
  have hpdeg := exponent_head_eq_natDegree hX F
  have hqdeg := exponent_head_eq_natDegree hX G
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, F, G, I, FieldInterpretation.withHeadInterpretation] at hpdeg hqdeg hqcval hpc hqc
  dsimp only [FieldInterpretation.withHeadInterpretation] at hdeg hk hkd ⊢
  have hq0 : ((Heads.polynomialOfFunction G.val).natDegree : ℝ) ≠ 0 := by
    rw [hpdeg, hqdeg] at hdeg
    intro h0
    change ((Heads.polynomialOfFunction F.val).natDegree : ℝ) = ((Heads.polynomialOfFunction G.val).natDegree : ℝ) + -1 * 1 at hdeg
    rw [h0] at hdeg
    have hn : 0 ≤ ((Heads.polynomialOfFunction F.val).natDegree : ℝ) := Nat.cast_nonneg _
    change _ = (0 : ℝ) + (-1) * 1 at hdeg
    linarith
  obtain ⟨D, hDer, dG⟩ := polynomial_derivative hD hGQ t
  have hid' := (hI _ _).1 hid t
  dsimp only [Heads.derivative, G, I, FieldInterpretation.withHeadInterpretation] at hDer dG
  dsimp only [FieldInterpretation.withHeadInterpretation, PartialFunction.val, PartialFunction.dom] at hid'
  rw [hDer.2] at hid'
  obtain ⟨_, _, he⟩ := hid'
  rw [hqcval, hqdeg] at he
  let pC := I.ext.bind Heads.polynomialCoefficient.sym [F.val] [I.ext.bind Heads.polynomialDegree.sym [F.val] []]
  let qC := (Heads.polynomialOfFunction G.val).leadingCoeff
  let deg := ((Heads.polynomialOfFunction G.val).natDegree : ℝ)
  let k := I.ext.fn "k" [qC]
  rw [hqcval] at hk hkd
  have hden : deg * qC ≠ 0 := mul_ne_zero hq0 (Polynomial.leadingCoeff_ne_zero.mpr (fun h => hq0 (by simp [h])))
  have hNZ : ∀ᶠ v in 𝓝 t, G.val v ≠ 0 := hF.mono fun v hv =>
    hv.2.2.elim id (K.ne_zero _ _)
  rw [hqcval]
  refine ⟨hNZ.mono fun v hv => ?_, ?_⟩
  · exact ⟨⟨⟨⟨hpSome, hdP⟩, hpSome, hpc⟩, ⟨hkd, (hGQ.choose_spec v).1⟩, mul_ne_zero hk hv⟩,
      ⟨⟨⟨hqSome, hdQ⟩, ⟨hqSome, hdQ⟩, hqSome, hqc⟩, Or.inl (by rw [hqdeg]; exact hden)⟩⟩
  rw [hqdeg]
  change HasDerivAt (fun v => pC * Real.log (k * G.val v) * (deg * qC)⁻¹) (F.val t * (G.val t)⁻¹) t
  change F.val t = pC * (deg * qC)⁻¹ * D at he
  have hvNZ := hNZ.self_of_nhds
  have hlog := (Real.hasDerivAt_log (mul_ne_zero hk hvNZ)).comp t (dG.const_mul k)
  refine ((hlog.const_mul pC).mul_const (deg * qC)⁻¹).congr_deriv ?_
  rw [he]
  field_simp
  rfl

private theorem polynomial_logarithm_cut_thin (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
      rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.conditions rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.body rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have K := (InterpretationLaws.complexWithHeads E).pow
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
      String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const,
      K.pow_neg_one, true_implies] at hc
  obtain ⟨⟨hpSome, hpQ⟩, ⟨hqSome, hqQ⟩, ⟨⟨_, hdP⟩, ⟨_, hdQ⟩, hdeg⟩, ⟨_, hid⟩, ⟨hkd, hk⟩, _⟩ := hc
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let F : PartialFunction ℂ := ⟨fun v => I.ext.fn "Pp" [v], fun v => I.ext.fnDefined "Pp" [v]⟩
  let G : PartialFunction ℂ := ⟨fun v => I.ext.fn "Qq" [v], fun v => I.ext.fnDefined "Qq" [v]⟩
  have hP := hE Heads.isPolynomial (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hC := hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hX := hE Heads.polynomialDegree (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
  have hFQ : Heads.IsPolynomialFunction F := (hP _ _).1 hpQ
  have hGQ : Heads.IsPolynomialFunction G := (hP _ _).1 hqQ
  obtain ⟨hqc, hqcval⟩ := polynomial_leading_coefficient hC hX hGQ
  have hpdeg := exponent_head_eq_natDegree hX F
  have hqdeg := exponent_head_eq_natDegree hX G
  dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, F, G, I, FieldInterpretation.withHeadInterpretation] at hpdeg hqdeg hqcval hqc
  dsimp only [FieldInterpretation.withHeadInterpretation] at hdeg hk hkd
  have hq0 : ((Heads.polynomialOfFunction G.val).natDegree : ℂ) ≠ 0 := by
    rw [hpdeg, hqdeg] at hdeg
    intro h0
    change ((Heads.polynomialOfFunction F.val).natDegree : ℂ) = ((Heads.polynomialOfFunction G.val).natDegree : ℂ) + -1 * 1 at hdeg
    rw [h0] at hdeg
    have hbad : ((Heads.polynomialOfFunction F.val).natDegree : ℂ) = ((-1 : ℤ) : ℂ) := by simpa using hdeg
    have hz : ((Heads.polynomialOfFunction F.val).natDegree : ℤ) = -1 := Int.cast_injective (by simpa using hbad :
      (((Heads.polynomialOfFunction F.val).natDegree : ℤ) : ℂ) = ((-1 : ℤ) : ℂ))
    omega
  rw [hqcval] at hk hkd
  have hvar := OSR.Toolkit.IsPolynomialFunction.hasNonzeroDerivativeNear hX hGQ (by
    change E.bind Heads.polynomialDegree.sym [fun v => E.fn "Qq" [v]] [] ≠ 0
    rw [Heads.polynomialDegree, hqdeg]
    exact hq0) t
  refine ⟨.of_forall fun v => ?_, ?_⟩
  · simp only [TermIsDefined, rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere,
      evalBodies, evalBodiesAsFunctions, Function.update_of_ne, Function.update_idem,
      Function.update_self, ite_true, ite_false, String.reduceEq, true_and, and_true, FieldInterpretation.withHeadInterpretation]
    exact ⟨⟨⟨⟨hqSome, hdQ⟩, hqSome, hqc⟩, by simpa only [hqcval] using hkd.2⟩, (hGQ.choose_spec v).1⟩
  · apply (hvar.const_mul hk).congr
    intro v
    simp only [exprValue, evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, evalBodiesAsFunctions, evalBodies, Function.update_self, Function.update_idem,
      Function.update_of_ne, ite_false, String.reduceEq, FieldInterpretation.withHeadInterpretation, hqcval]
    rfl

theorem rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads, AllHeadsHaveMeaning, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree, Heads.identicallyEqual, Heads.derivative], ?_⟩
  intro E hE
  refine ⟨?_, ?_⟩
  · exact polynomial_logarithm_cut_thin E hE
  · change AntiderivativeHoldsForAllExponents _ _ "x" rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.conditions
      (undefinedOnBranchCutsOf rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.body rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.offCutComplex) rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.result
    intro env hc t ht
    have hF := ht.mono fun u hu => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hu).1
    have hCut := ht.mono fun u hu => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hu).2
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    clear ht
    have K := (InterpretationLaws.complexWithHeads E).pow
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm, ConditionHoldsWithPowers, Expr.closed, Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_or, or_true, toInt?_ofNat, false_implies, Int.reduceNeg, Int.reduceLT, implies_true, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, eval, evalArguments, Defined, DefinedArguments, evalBodies,
      evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, DefinedSomewhere, DefinedSomewhereWithPowers,
      String.reduceEq, Function.update_of_ne, Function.update_self, ite_true, ite_false,
      true_and, and_true, ne_eq, not_false_eq_true, Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero,
      zpow_neg, zpow_one, zpow_ofNat, pow_one, toInt_neg_one, exists_eq_left', Option.some.injEq, exists_const,
      K.pow_neg_one, true_implies] at hc hF ⊢
    obtain ⟨⟨hpSome, hpQ⟩, ⟨hqSome, hqQ⟩, ⟨⟨_, hdP⟩, ⟨_, hdQ⟩, hdeg⟩, ⟨_, hid⟩, ⟨hkd, hk⟩, _⟩ := hc
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let F : PartialFunction ℂ := ⟨fun v => I.ext.fn "Pp" [v], fun v => I.ext.fnDefined "Pp" [v]⟩
    let G : PartialFunction ℂ := ⟨fun v => I.ext.fn "Qq" [v], fun v => I.ext.fnDefined "Qq" [v]⟩
    have hP := hE Heads.isPolynomial (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
    have hC := hE Heads.polynomialCoefficient (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
    have hX := hE Heads.polynomialDegree (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
    have hD := hE Heads.derivative (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
    have hI := hE Heads.identicallyEqual (by simp [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts.heads, rubi01_04_01Rule024PolynomialOverPolynomialClosedForm.heads]) _ rfl
    have hFQ : Heads.IsPolynomialFunction F := (hP _ _).1 hpQ
    have hGQ : Heads.IsPolynomialFunction G := (hP _ _).1 hqQ
    obtain ⟨hpc, _⟩ := polynomial_leading_coefficient hC hX hFQ
    obtain ⟨hqc, hqcval⟩ := polynomial_leading_coefficient hC hX hGQ
    have hpdeg := exponent_head_eq_natDegree hX F
    have hqdeg := exponent_head_eq_natDegree hX G
    dsimp only [Heads.polynomialDegree, Heads.polynomialCoefficient, F, G, I, FieldInterpretation.withHeadInterpretation] at hpdeg hqdeg hqcval hpc hqc
    dsimp only [FieldInterpretation.withHeadInterpretation] at hdeg hk hkd ⊢
    have hq0 : ((Heads.polynomialOfFunction G.val).natDegree : ℂ) ≠ 0 := by
      rw [hpdeg, hqdeg] at hdeg
      intro h0
      change ((Heads.polynomialOfFunction F.val).natDegree : ℂ) = ((Heads.polynomialOfFunction G.val).natDegree : ℂ) + -1 * 1 at hdeg
      rw [h0] at hdeg
      have hbad : ((Heads.polynomialOfFunction F.val).natDegree : ℂ) = ((-1 : ℤ) : ℂ) := by simpa using hdeg
      have hz : ((Heads.polynomialOfFunction F.val).natDegree : ℤ) = -1 := Int.cast_injective (by simpa using hbad :
        (((Heads.polynomialOfFunction F.val).natDegree : ℤ) : ℂ) = ((-1 : ℤ) : ℂ))
      omega
    obtain ⟨D, hDer, dG⟩ := polynomial_derivative hD hGQ t
    have hid' := (hI _ _).1 hid t
    dsimp only [Heads.derivative, G, I, FieldInterpretation.withHeadInterpretation] at hDer dG
    dsimp only [FieldInterpretation.withHeadInterpretation, PartialFunction.val, PartialFunction.dom] at hid'
    rw [hDer.2] at hid'
    obtain ⟨_, _, he⟩ := hid'
    rw [hqcval, hqdeg] at he
    let pC := I.ext.bind Heads.polynomialCoefficient.sym [F.val] [I.ext.bind Heads.polynomialDegree.sym [F.val] []]
    let qC := (Heads.polynomialOfFunction G.val).leadingCoeff
    let deg := ((Heads.polynomialOfFunction G.val).natDegree : ℂ)
    let k := I.ext.fn "k" [qC]
    rw [hqcval] at hk hkd
    have hden : deg * qC ≠ 0 := mul_ne_zero hq0 (Polynomial.leadingCoeff_ne_zero.mpr (fun h => hq0 (by simp [h])))
    simp only [rubi01_04_01Rule024PolynomialOverPolynomialClosedFormAwayFromBranchCuts, List.mem_singleton, forall_eq, evalWithPowers, evalArgumentsWithPowers,
      evalBodiesAsFunctions, evalBodies, eval, evalArguments, evalBodiesAsFunctionsWithPowers, String.reduceEq, Function.update_self, Function.update_of_ne,
      ite_true, ite_false, FieldInterpretation.withHeadInterpretation, hqcval] at hCut
    have hSlit : ∀ᶠ v in 𝓝 t, k * G.val v ∈ Complex.slitPlane := by
      exact hCut.mono fun _ hv => hv.2
    have hslit := hSlit.self_of_nhds
    have hNZ : ∀ᶠ v in 𝓝 t, G.val v ≠ 0 := hF.mono fun v hv =>
      hv.2.2.elim id (K.ne_zero _ _)
    rw [hqcval]
    refine ⟨hSlit.mono fun v hv => ?_, ?_⟩
    · exact ⟨⟨⟨⟨hpSome, hdP⟩, hpSome, hpc⟩, ⟨hkd, (hGQ.choose_spec v).1⟩, Complex.slitPlane_ne_zero hv⟩,
        ⟨⟨⟨hqSome, hdQ⟩, ⟨hqSome, hdQ⟩, hqSome, hqc⟩, Or.inl (by rw [hqdeg]; exact hden)⟩⟩
    rw [hqdeg]
    change HasDerivAt (fun v => pC * Complex.log (k * G.val v) * (deg * qC)⁻¹) (F.val t * (G.val t)⁻¹) t
    change F.val t = pC * (deg * qC)⁻¹ * D at he
    have hvNZ := hNZ.self_of_nhds
    have hlog := (Complex.hasDerivAt_log hslit).comp t (dG.const_mul k)
    refine ((hlog.const_mul pC).mul_const (deg * qC)⁻¹).congr_deriv ?_
    rw [he]
    have hk0 : k ≠ 0 := hk
    field_simp [hk0]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
public import OSR.Toolkit.ReciprocalCutInstances
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Integration by parts with a logarithm in the undifferentiated factor -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Restrict only the logarithm whose derivative the parts formula uses. -/
private theorem log_weight_parts_data {E : HeadInterpretation ℂ} {F e : Expr} {env : String → ℂ}
    (h : TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      env (undefinedOnBranchCutsOf F [e])) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    TermIsDefined I P env F ∧ exprValue I P env (undefinedOnBranchCutsOf F [e]) = exprValue I P env F ∧
      FunctionHasDerivativeAt I .ln (exprValue I P env e) ∧ exprValue I P env e ≠ 0 := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨hF, hE⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex F [e]).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have hslit : exprValue I P env e ∈ Complex.slitPlane := by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    exact (hE e (List.mem_singleton_self _)).2
  have hn : ∀ᶠ v in 𝓝 (exprValue I P env e), v ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds hslit
  refine ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF, ?_,
    ⟨Complex.hasDerivAt_log hslit, hn.mono fun _ =>
      Complex.slitPlane_ne_zero⟩, Complex.slitPlane_ne_zero hslit⟩
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
    evalWithPowers_undefinedOnBranchCutsOf]

/-- The logarithm in the residual integrand is evaluated but not differentiated. -/
def rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut : CalculusRule :=
  { rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut"
    offCutComplex := [.app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]
    conditions := [.ne (.var "f") (.int 0), .ne (.var "r") (.int 0)] }

noncomputable def rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF _ y z hz => ?_
  obtain ⟨hF, hval, ⟨s0, o0⟩, n0⟩ := log_weight_parts_data hF
  erw [hval]
  simp only [rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, FunctionHasDerivativeAt, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF s0 o0 n0 hz ⊢
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : (PowerExtension.complexWithHeads E).powDefined x (env "r") := hF.2.1
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : (PowerExtension.complexWithHeads E).pow x (env "r" + -1) = (PowerExtension.complexWithHeads E).pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : ℂ)) = env "r" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | exact hF.1.1.1 | exact hF.1.2 | tauto | ring1 | (simp only [r5]; field_simp; ring1)

/-- The logarithm in the residual integrand is evaluated but not differentiated. -/
def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut : CalculusRule :=
  { rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut"
    offCutComplex := [.app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]
    conditions := [.ne (.var "f") (.int 0), .ne (.var "r") (.int 0)] }

noncomputable def rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2"))))
    (T' := derivative% {rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.var "r")) (.var "I2")))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF _ y z hz => ?_
  obtain ⟨hF, hval, ⟨s0, o0⟩, n0⟩ := log_weight_parts_data hF
  erw [hval]
  simp only [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, FunctionHasDerivativeAt, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF s0 o0 n0 hz ⊢
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : (PowerExtension.complexWithHeads E).powDefined x (env "r") := hF.2.1
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : (PowerExtension.complexWithHeads E).pow x (env "r" + -1) = (PowerExtension.complexWithHeads E).pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : ℂ)) = env "r" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | exact hF.1.1 | exact hF.1.2.1.1 | exact hF.1.2.2 | tauto | ring1 | (simp only [r5]; field_simp; ring1)

/-- The logarithm in the residual integrand is evaluated but not differentiated. -/
def rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut : CalculusRule :=
  { rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut"
    offCutComplex := [.app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]
    conditions := [.ne (.var "f") (.int 0), .ne (.var "r") (.int 0)] }

noncomputable def rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF _ y z hz => ?_
  obtain ⟨hF, hval, ⟨s0, o0⟩, n0⟩ := log_weight_parts_data hF
  erw [hval]
  simp only [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, FunctionHasDerivativeAt, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF s0 o0 n0 hz ⊢
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : (PowerExtension.complexWithHeads E).powDefined x (env "r") := hF.2.1
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : (PowerExtension.complexWithHeads E).pow x (env "r" + -1) = (PowerExtension.complexWithHeads E).pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : ℂ)) = env "r" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | exact hF.1.1.1 | exact hF.1.2 | tauto | ring1 | (simp only [r5]; field_simp; ring1)

/-- The logarithm in the residual integrand is evaluated but not differentiated. -/
def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut : CalculusRule :=
  { rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut"
    offCutComplex := [.app2 .mul (.var "f") (.pow (.var "x") (.var "r"))]
    conditions := [.ne (.var "f") (.int 0), .ne (.var "r") (.int 0)] }

noncomputable def rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.shared_integral_reduction_holds (V := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2
      .mul (.var "f") (.pow (.var "x") (.var "r")))))))
    (V' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .add (.var "d") (.app2 .mul (.var "e") (.app1 .ln (.app2 .mul (.var "f")
          (.pow (.var "x") (.var "r"))))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF _ y z hz => ?_
  obtain ⟨hF, hval, ⟨s0, o0⟩, n0⟩ := log_weight_parts_data hF
  erw [hval]
  simp only [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, IsDifferentiableTerm, FunctionHasDerivativeAt, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hF s0 o0 n0 hz ⊢
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : (PowerExtension.complexWithHeads E).powDefined x (env "r") := hF.2.1
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : (PowerExtension.complexWithHeads E).pow x (env "r" + -1) = (PowerExtension.complexWithHeads E).pow x (env "r") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : ℂ)) = env "r" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t5
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | exact hF.1.1 | exact hF.1.2.1.1 | exact hF.1.2.2 | tauto | ring1 | (simp only [r5]; field_simp; ring1)

/-- The logarithm in the residual integrand is evaluated but not differentiated. -/
def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut : CalculusRule :=
  { rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
    id := "integration.rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut"
    offCutComplex := [.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r"))]
    conditions := [.ne (.var "d") (.int 0), .ne (.var "f") (.int 0), .ne (.var "m") (.int 0), .ne (.var "r") (.int 0)] }

noncomputable def rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads : List HeadSemantics := []

set_option maxHeartbeats 800000 in
theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.heads], fun E _ =>
    ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.shared_integral_reduction_holds (V := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e")
      (.app2 .mul (.var "f") (.pow (.var "x") (.var "m")))) (.var "r")))))
    (V' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app1 .ln (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var
          "f") (.pow (.var "x") (.var "m")))) (.var "r"))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var "m"))
        (.var "r")) (.var "I2")))
    (T' := derivative% {rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "f")) (.var
          "m")) (.var "r")) (.var "I2"))
      integrals := [("I2", .int 0)]})
    (.inl rfl) rfl rfl (by decide) fun env _ x hF _ y z hz => ?_
  obtain ⟨hF, hval, ⟨s0, o0⟩, n0⟩ := log_weight_parts_data hF
  erw [hval]
  simp only [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, true_and, and_true, Bool.and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, mul_one, IsDifferentiableTerm, FunctionHasDerivativeAt, Expr.varList, List.mem_append,
    List.mem_cons, List.not_mem_nil, or_false, or_true] at hF s0 o0 n0 hz ⊢
  have a0 := left_ne_zero_of_mul n0
  have b0 := right_ne_zero_of_mul n0
  have d5 : (PowerExtension.complexWithHeads E).powDefined (env "e" + (env "f" * (PowerExtension.complexWithHeads E).pow x (env "m"))) (env "r") := hF.1.2.1.2
  have n5 := L.pow.ne_zero _ _ d5
  have m5 := L.alg.ne_zero _ _ d5
  have t5 := L.pow.shift_defined _ _ (-1) d5
  have r5 : (PowerExtension.complexWithHeads E).pow (env "e" + (env "f" * (PowerExtension.complexWithHeads E).pow x (env "m"))) (env "r" + -1) = (PowerExtension.complexWithHeads E).pow (env "e" + (env
      "f" * (PowerExtension.complexWithHeads E).pow x (env "m"))) (env "r") * (env "e" + (env "f" * (PowerExtension.complexWithHeads E).pow x (env "m")))⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n5 (rfl : (env "r" + ((-1 : ℤ) : ℂ)) = env "r" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t5
  have d11 : (PowerExtension.complexWithHeads E).powDefined x (env "m") := hF.1.2.1.1
  have n11 := L.pow.ne_zero _ _ d11
  have m11 := L.alg.ne_zero _ _ d11
  have t11 := L.pow.shift_defined _ _ (-1) d11
  have r11 : (PowerExtension.complexWithHeads E).pow x (env "m" + -1) = (PowerExtension.complexWithHeads E).pow x (env "m") * x⁻¹ := by
    have := L.pow.pow_eq_pow_mul_zpow (-1) n11 (rfl : (env "m" + ((-1 : ℤ) : ℂ)) = env "m" + ((-1 : ℤ) : ℂ))
    simpa using this
  push_cast at t11
  subst hz
  repeat' apply And.intro
  all_goals first | assumption | exact hF.1.1 | exact hF.2.1.1 | exact hF.2.2 | tauto | ring1 | (simp only [r5, r11]; field_simp; ring1)

def logWeightCutSample (s : String) : ℂ := if s = "c" then -1 else 1

/-- The removed cut fails at `x=1`, while the retained cut and the body hold nearby. -/
def LogWeightCutPoint (r : CalculusRule) (removed : Expr) : Prop :=
  let I := FieldInterpretation.complex.withHeadInterpretation reciprocalCutHeads
  let P := PowerExtension.complexWithHeads reciprocalCutHeads
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P logWeightCutSample c) ∧
    (∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers I P (Function.update logWeightCutSample "x" x)
      (undefinedOnBranchCutsOf r.body r.offCutComplex)) ∧
    evalWithPowers I P (Function.update logWeightCutSample "x" 1) removed ∉ Complex.slitPlane

private theorem log_weight_sample_near : ∀ᶠ x : ℂ in 𝓝 1,
    x ∈ Complex.slitPlane ∧ 1 + x ∈ Complex.slitPlane ∧ 1 + Complex.log (-x) ≠ 0 := by
  have h : ∀ᶠ x : ℂ in 𝓝 1, 0 < x.re :=
    Complex.continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num : 0 < (1 : ℂ).re))
  filter_upwards [h] with x hx
  have hx0 := Complex.slitPlane_ne_zero (Or.inl hx : x ∈ Complex.slitPlane)
  refine ⟨Or.inl hx, Or.inl (by simpa using add_pos zero_lt_one hx), fun hz => ?_⟩
  have hl : Complex.log (-x) = -1 := by linear_combination hz
  have eq := (Complex.exp_log (neg_ne_zero.2 hx0)).symm.trans (congrArg Complex.exp hl)
  have eq' := congrArg Complex.re eq
  rw [show Complex.exp (-1) = (Real.exp (-1) : ℂ) by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using
    (Complex.ofReal_exp (-1 : ℝ)).symm, Complex.ofReal_re, Complex.neg_re] at eq'
  linarith [Real.exp_pos (-1)]

theorem rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_instance :
    LogWeightCutPoint rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.offCutComplex[0]! := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]
  · filter_upwards [log_weight_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx.1
    have hy0 := Complex.slitPlane_ne_zero hx.2.1
    have hxCut := hx.1
    have hyCut := hx.2.1
    change 0 < x.re ∨ x.im ≠ 0 at hxCut
    change 0 < (1+x).re ∨ (1+x).im ≠ 0 at hyCut
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hyCut
    rw [show rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.offCutComplex = _ from rfl]
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩
    · integral_cut_point_values [rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
    · intro e he
      obtain rfl := List.mem_singleton.1 he
      integral_cut_point_values [rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
  · integral_cut_point_values [rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule033PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]

theorem rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_instance :
    LogWeightCutPoint rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.offCutComplex[0]! := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]
  · filter_upwards [log_weight_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx.1
    have hy0 := Complex.slitPlane_ne_zero hx.2.1
    have hxCut := hx.1
    have hyCut := hx.2.1
    change 0 < x.re ∨ x.im ≠ 0 at hxCut
    change 0 < (1+x).re ∨ (1+x).im ≠ 0 at hyCut
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hyCut
    rw [show rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.offCutComplex = _ from rfl]
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩
    · integral_cut_point_values [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
    · intro e he
      obtain rfl := List.mem_singleton.1 he
      integral_cut_point_values [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
  · integral_cut_point_values [rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05Rule038XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]

theorem rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_instance :
    LogWeightCutPoint rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.offCutComplex[0]! := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]
  · filter_upwards [log_weight_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx.1
    have hy0 := Complex.slitPlane_ne_zero hx.2.1
    have hxCut := hx.1
    have hyCut := hx.2.1
    change 0 < x.re ∨ x.im ≠ 0 at hxCut
    change 0 < (1+x).re ∨ (1+x).im ≠ 0 at hyCut
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hyCut
    rw [show rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.offCutComplex = _ from rfl]
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩
    · integral_cut_point_values [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
    · intro e he
      obtain rfl := List.mem_singleton.1 he
      integral_cut_point_values [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
  · integral_cut_point_values [rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule050PowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]

theorem rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_instance :
    LogWeightCutPoint rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts.offCutComplex[0]! := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]
  · filter_upwards [log_weight_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx.1
    have hy0 := Complex.slitPlane_ne_zero hx.2.1
    have hxCut := hx.1
    have hyCut := hx.2.1
    change 0 < x.re ∨ x.im ≠ 0 at hxCut
    change 0 < (1+x).re ∨ (1+x).im ≠ 0 at hyCut
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hyCut
    rw [show rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.offCutComplex = _ from rfl]
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩
    · integral_cut_point_values [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
    · intro e he
      obtain rfl := List.mem_singleton.1 he
      integral_cut_point_values [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
  · integral_cut_point_values [rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule051XPowerTimesPowerOfLinearInLogOfXPowerTimesLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]

theorem rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut_instance :
    LogWeightCutPoint rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts.offCutComplex[1]! := by
  refine ⟨?_, ?_, ?_⟩
  · integral_cut_point_values [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]
  · filter_upwards [log_weight_sample_near] with x hx
    have hx0 := Complex.slitPlane_ne_zero hx.1
    have hy0 := Complex.slitPlane_ne_zero hx.2.1
    have hxCut := hx.1
    have hyCut := hx.2.1
    change 0 < x.re ∨ x.im ≠ 0 at hxCut
    change 0 < (1+x).re ∨ (1+x).im ≠ 0 at hyCut
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add] at hyCut
    rw [show rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut.offCutComplex = _ from rfl]
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩
    · integral_cut_point_values [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
    · intro e he
      obtain rfl := List.mem_singleton.1 he
      integral_cut_point_values [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts]
      norm_num [logWeightCutSample]
      have hp : ∃ k : ℤ, (1 : ℂ) = k := ⟨1, by norm_num⟩
      tauto
  · integral_cut_point_values [rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByPartsAcrossUndifferentiatedLogCut, rubi03_01_05UnreleasedRule057XPowerTimesLogOfBinomialPowerTimesPowerOfLinearInLogOfXPowerByParts]
    norm_num [logWeightCutSample]

end OSR.Rubi

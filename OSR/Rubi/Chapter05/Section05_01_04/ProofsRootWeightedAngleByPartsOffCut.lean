module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter05.Section05_01_04.StatedRules013To062AndUnreleasedRules055To060
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.SharedIntegrals

@[expose] public section
noncomputable section

/-! # Inverse-angle reductions by parts off the printed square-root cut -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def inverseAngleQuadraticRadicand : Expr :=
  .app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))

private theorem inverseAngleQuadraticRadicand_thin (E : HeadInterpretation ℂ) (F : Expr) (c : Condition) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" [c, .or (.ne (.var "e") (.int 0)) (.ne (.app2 .root (.var "d") (.int 2)) (.int 0))]
        F [inverseAngleQuadraticRadicand] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t _ e he => ?_
  rcases List.mem_singleton.1 he with rfl
  have K := PowerDerivativeLaws.complexWithHeads E
  have h := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have key : (env "e" ≠ 0) ∨ env "d" ∈ Complex.slitPlane := by
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at h
    exact h.imp_right fun ⟨hr, h0⟩ => hr.2.resolve_right fun hz =>
      pow_ne_zero 2 h0 (((InverseFunctionDerivativeLaws.complex_with_heads E).root_sq _ hr).trans hz)
  refine ⟨Filter.Eventually.of_forall fun v => by simp [inverseAngleQuadraticRadicand, DefinedWithPowers, evalWithPowers, K.pow_two], ?_⟩
  rcases key with h | h
  · exact .inl (by simpa [inverseAngleQuadraticRadicand, evalWithPowers, K.pow_two] using ((HasNonzeroDerivativeNear.sq t).const_mul h).const_add (env "d"))
  · by_cases he : env "e" = 0
    · exact .inr (Filter.Eventually.of_forall fun v => by simpa [inverseAngleQuadraticRadicand, evalWithPowers, he] using h)
    · exact .inl (by simpa [inverseAngleQuadraticRadicand, evalWithPowers, K.pow_two] using ((HasNonzeroDerivativeNear.sq t).const_mul he).const_add (env "d"))

/-- `rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut`, with the condition in the older form: the power has a value off the cut only. -/
def rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers : CalculusRule := { rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts with
  id := "integration.rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:57"
  offCutComplex := [inverseAngleQuadraticRadicand]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .or (.ne (.var "e") (.int 0)) (.ne (.app2 .root (.var "d") (.int 2)) (.int 0))] }

def rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers_holds_of_laws (E : HeadInterpretation ℂ) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.conditions (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand]) rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.result
        rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.integrals := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let ic := InverseFunctionDerivativeLaws.complex_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2
      .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsin (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c"))
        (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x")
        (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul
        (.int (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int
        (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .mul
        (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2))))
        (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1))
        (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers with
      result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2
          .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int
          2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int
          (-1)) (.pow (.var "c") (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  have hstrip (v : ℂ) (h : TermIsDefined I P (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand])) :=
    (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have j0' := (hstrip x hF).2 _ List.mem_cons_self
  have hF' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hstrip x hF).1
  have hN' := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hstrip v hv).1
  have hval : exprValue I P (Function.update env "x" x)
      (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand]) =
      exprValue I P (Function.update env "x" x) rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.body := by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  rw [hval]
  clear hF hN
  simp only [rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers, rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF' hN' hz ⊢
  obtain ⟨he, _⟩ := hb
  have l0 : I.fnDefined .arcsin (env "c" * x) := hF'.2
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN'.mono fun _ hv => hv.2)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arcsin ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := hF'.1.2
  have w0 := L.pow.ne_zero _ _ d0'
  have K := PowerDerivativeLaws.complexWithHeads E
  have j0 : I.rootDefined (env "d" + env "e" * x ^ 2) 2 := by
    have hj := j0'.2
    simp [inverseAngleQuadraticRadicand, evalWithPowers, K.pow_two] at hj
    refine ⟨(I.toInt?_eq _ _).2 (by norm_num), Or.inl hj⟩
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹ = 1 :=
      mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + (env "c" ^ 2) * (1 + (((-1) * env "c" ^
      2) * x ^ 2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹ *
        he - env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 - env "c" ^ 2 * (1 + (((-1) * env "c"
        ^ 2) * x ^ 2))⁻¹ * c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (((-1) * env
      "c" ^ 2) * x ^ 2)) 2) = (I.root (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  dsimp only [I, P] at *
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | exact hF'.1.1
    | exact j0.1
    | exact j0.2
    | exact g1.2

    | solve | tauto
    | solve | ring1
    | linear_combination (((-1) * env "b") * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) *
        (I.root (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2)⁻¹ * x * key - (((-1) * env "b") * env "c")
        * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹
        * (-1 * env "c" ^ 2 * (2 * x))) * key2
    | (rw [e0]; linear_combination (1) * (((-1) * env "b") * env "c") * (I.root (1 + (((-1)
        * env "c" ^ 2) * x ^ 2)) 2)⁻¹ * y * qq)

theorem rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers_holds_complex :
    CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.heads rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.heads], fun E _ =>
    ⟨inverseAngleQuadraticRadicand_thin E _ _, rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers_holds_of_laws E⟩⟩

/-- `rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut`, with the condition in the older form: the power has a value off the cut only. -/
def rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers : CalculusRule := { rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts with
  id := "integration.rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers"
  legacyId := some "rubi:5 Inverse trig functions/5.1 Inverse sine/5.1.4 (f x)^m (d+e x^2)^p (a+b arcsin(c x))^n:58"
  offCutComplex := [inverseAngleQuadraticRadicand]
  conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .or (.ne (.var "e") (.int 0)) (.ne (.app2 .root (.var "d") (.int 2)) (.int 0))] }

def rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.heads : List HeadSemantics := []

private theorem rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers_holds_of_laws (E : HeadInterpretation ℂ) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.conditions (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand]) rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.result
        rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.integrals := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  let ic := InverseFunctionDerivativeLaws.complex_with_heads E
  refine L.shared_integral_rewriting_holds (V := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2
      .mul (.var "c") (.var "x"))))))
    (V' := derivative% {rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers with
      result := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arccos (.app2 .mul (.var
          "c") (.var "x")))))
      integrals := []})
    (T := (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root
        (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
        (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c")
        (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I2")))
    (C := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2 .add
        (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2
        .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int 2)))
        (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))))
    (C' := derivative% {rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers with
      result := (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .root (.app2
          .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.pow
          (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c")
          (.int 2))) (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))
      integrals := []})
    (.inl rfl) rfl rfl (by decide) (1) (.inl ⟨rfl, rfl⟩)
    fun env hb x hF hN y z hz => ?_
  have hstrip (v : ℂ) (h : TermIsDefined I P (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand])) :=
    (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have j0' := (hstrip x hF).2 _ List.mem_cons_self
  have hF' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hstrip x hF).1
  have hN' := hN.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (hstrip v hv).1
  have hval : exprValue I P (Function.update env "x" x)
      (undefinedOnBranchCutsOf rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.body [inverseAngleQuadraticRadicand]) =
      exprValue I P (Function.update env "x" x) rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.body := by
    rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  rw [hval]
  clear hF hN
  simp only [rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers, rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByParts, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
    Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
    zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat, one_mul,
    mul_one, IsEmpty.forall_iff, IsDifferentiableTerm, Expr.varList, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, or_true] at hb hF' hN' hz ⊢
  obtain ⟨he, _⟩ := hb
  have l0 : I.fnDefined .arccos (env "c" * x) := hF'.2
  obtain ⟨g1, g2⟩ := ic.eventually_root_defined_and_ne_zero_of_arcsin_mul (r := fun w => (1 + (((-1) * env "c" ^ 2) * w ^ 2))) (c :=
      env "c") (hN'.mono fun v hv => (ic.arccos_iff _).1 hv.2)
    (fun w => by ring)
  replace g1 := g1.self_of_nhds
  replace g2 := g2.self_of_nhds
  have z0 : 1 - (env "c" * x) ^ 2 ≠ 0 := fun h => pow_ne_zero 2 g2
    ((ic.root_sq _ g1).trans ((by ring : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) = 1 - (env "c" * x)
        ^ 2).trans h))
  obtain ⟨s0, o0⟩ := FunctionHasDerivativeAt.arccos ic l0 z0 rfl
  have e0 : 1 + -(env "c" * x) ^ 2 = (1 + (((-1) * env "c" ^ 2) * x ^ 2)) := by ring
  have d0' : P.powDefined (env "d" + (env "e" * x ^ 2)) (env "p") := hF'.1.2
  have w0 := L.pow.ne_zero _ _ d0'
  have K := PowerDerivativeLaws.complexWithHeads E
  have j0 : I.rootDefined (env "d" + env "e" * x ^ 2) 2 := by
    have hj := j0'.2
    simp [inverseAngleQuadraticRadicand, evalWithPowers, K.pow_two] at hj
    refine ⟨(I.toInt?_eq _ _).2 (by norm_num), Or.inl hj⟩
  have q0 := ic.root_ne_zero j0 w0
  have u0 := ic.root_sq _ j0
  have u1 := ic.root_sq _ g1
  have w1 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) ≠ 0 := fun h => pow_ne_zero 2 g2 (u1.trans h)
  have c0 : (env "d" + (env "e" * x ^ 2)) * (env "d" + (env "e" * x ^ 2))⁻¹ = 1 := mul_inv_cancel₀
      w0
  have c1 : (1 + (((-1) * env "c" ^ 2) * x ^ 2)) * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹ = 1 :=
      mul_inv_cancel₀ w1
  have key : env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ + (env "c" ^ 2) * (1 + (((-1) * env "c" ^
      2) * x ^ 2))⁻¹ = 0 := by
    linear_combination (env "d" + (env "e" * x ^ 2))⁻¹ * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹ *
        he - env "e" * (env "d" + (env "e" * x ^ 2))⁻¹ * c1 - env "c" ^ 2 * (1 + (((-1) * env "c"
        ^ 2) * x ^ 2))⁻¹ * c0
  have qq : (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root (env "d" + (env "e" * x ^ 2)) 2)⁻¹
      = 1 :=
    mul_inv_cancel₀ q0
  have key2 : ((I.root (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2) ^ 2)⁻¹ * (I.root (1 + (((-1) * env
      "c" ^ 2) * x ^ 2)) 2) = (I.root (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2)⁻¹ := by
    have := g2
    field_simp
  dsimp only [I, P] at *
  subst hz
  repeat' apply And.intro
  all_goals first
    | assumption
    | exact hF'.1.1
    | exact j0.1
    | exact j0.2
    | exact g1.2

    | solve | tauto
    | solve | ring1
    | linear_combination (env "b" * env "c") * (I.root (env "d" + (env "e" * x ^ 2)) 2) * (I.root
        (1 + (((-1) * env "c" ^ 2) * x ^ 2)) 2)⁻¹ * x * key - (env "b" * env "c") * (I.root (env
        "d" + (env "e" * x ^ 2)) 2) * (2⁻¹ * (1 + (((-1) * env "c" ^ 2) * x ^ 2))⁻¹ * (-1 * env
        "c" ^ 2 * (2 * x))) * key2
    | (rw [e0]; linear_combination (1) * (env "b" * env "c") * (I.root (1 + (((-1) * env
        "c" ^ 2) * x ^ 2)) 2)⁻¹ * y * qq)

theorem rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers_holds_complex :
    CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.heads rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.heads], fun E _ =>
    ⟨inverseAngleQuadraticRadicand_thin E _ _, rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers_holds_of_laws E⟩⟩

end

open OSR.Calculus in
/-- The printed square root need only be defined on the part of the plane in use. -/
def rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut : CalculusRule :=
  { rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers with
    id := "integration.rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .or (.ne (.var "e") (.int 0)) (.offCutComplex (.var "d"))] }

noncomputable def rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut_holds_complex :
    rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.conditions) (by decide) (by simp [rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers.heads])
    rubi05_01_04UnreleasedRule057XPowerTimesQuadraticBinomialPowerTimesLinearInArcsinByPartsAwayFromRadicandCut.withDefinedPowers_holds_complex

open OSR.Calculus in
/-- The printed square root need only be defined on the part of the plane in use. -/
def rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut : CalculusRule :=
  { rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers with
    id := "integration.rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut"
    conditions := [.eq (.app2 .add (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")) (.var "e")) (.int 0),
    .or (.ne (.var "e") (.int 0)) (.offCutComplex (.var "d"))] }

noncomputable def rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.heads : List HeadSemantics := [OSR.Heads.offCutComplex]

theorem rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut_holds_complex :
    rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.HoldsForAllExponentsWithHeads rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.heads .complex := .of_off_all_cuts (by decide) <|
  OSR.FractionalPower.holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.conditions) (by decide) (by simp [rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers.heads])
    rubi05_01_04UnreleasedRule058XPowerTimesQuadraticBinomialPowerTimesLinearInArccosByPartsAwayFromRadicandCut.withDefinedPowers_holds_complex

end OSR.Rubi

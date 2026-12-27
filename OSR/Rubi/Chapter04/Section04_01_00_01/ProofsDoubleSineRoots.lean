module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter04.Section04_01_00_01.StatedRules002To029
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev doubleSine : Expr := (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x"))))
abbrev doubleSineRoot : Expr := (.app2 .root (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2))
abbrev doubleSineRootFactor : Expr := (.app2 .mul (.app2 .mul (.app2 .root (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2)) (.app2 .root (.app2 .mul (.var "b") (.app1 .cos (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.int 2))) (.pow (.app2 .root (.app1 .sin (.app2 .add (.app2 .mul (.int 2) (.var "e")) (.app2 .mul (.app2 .mul (.int 2) (.var "f")) (.var "x")))) (.int 2)) (.int (-1))))
abbrev realDoubleSineRoot : Expr := .app2 .root (.app1 .abs doubleSine) (.int 2)
abbrev realDoubleSineFactor : Expr :=
  .app2 .root (.app2 .mul (.app1 .abs (.app2 .mul (.var "a") (.var "b"))) (.pow (.int 2) (.int (-1)))) (.int 2)

def rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting with
    id := "integration.rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAbsoluteValueForm"
    result := .app2 .mul realDoubleSineFactor (.var "I1")
    integrals := [("I1", realDoubleSineRoot)] }

/-- Instance: `a = b = f = 1`, `e = 0`, and `x = π/4`. -/
theorem rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAbsoluteValueForm_holds_real : rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  refine InterpretationLaws.real.reduction_holds_of_factor_values_near (by decide) fun env hc t hF => ?_
  refine ⟨Real.sqrt (|env "a" * env "b"| * (2 : ℝ)⁻¹), .of_forall fun x hx => ?_⟩
  simp only [rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAbsoluteValueForm, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, realDoubleSineRoot, realDoubleSineFactor, doubleSine,
    AllIntegrandsDefined, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self, String.reduceEq,
    ne_eq, not_false_eq_true, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, true_and, and_true,
    forall_const, zpow_neg, zpow_one, OfNat.ofNat_ne_zero] at hx ⊢
  obtain ⟨⟨_, hA⟩, ⟨_, hB⟩⟩ := hx
  change 0 ≤ env "a" * Real.sin (env "e" + env "f" * x) at hA
  change 0 ≤ env "b" * Real.cos (env "e" + env "f" * x) at hB
  refine ⟨⟨trivial, ⟨by exact intValue_real_two, abs_nonneg _⟩⟩, ⟨trivial, ⟨by exact intValue_real_two, mul_nonneg (abs_nonneg _) (by positivity)⟩⟩, rfl, ?_⟩
  change √(|env "a" * env "b"| * (2 : ℝ)⁻¹) * √|Real.sin (2 * env "e" + 2 * env "f" * x)| =
    √(env "a" * Real.sin (env "e" + env "f" * x)) * √(env "b" * Real.cos (env "e" + env "f" * x))
  rw [← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (by positivity)), ← Real.sqrt_mul hA]
  congr 1
  rw [show 2 * env "e" + 2 * env "f" * x = 2 * (env "e" + env "f" * x) by ring, Real.sin_two_mul]
  calc
    _ = |(env "a" * Real.sin (env "e" + env "f" * x)) * (env "b" * Real.cos (env "e" + env "f" * x))| := by
      simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    _ = _ := abs_of_nonneg (mul_nonneg hA hB)

def rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting with
    id := "integration.rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts"
    offCutComplex := [doubleSine] }

private theorem double_sine_cut_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.body rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  have hf : env "f" ≠ 0 := by
    simpa [rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
  obtain rfl : e = doubleSine := List.mem_singleton.1 he
  refine ⟨.of_forall fun x => by simp [doubleSine, TermIsDefined],
    (hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := 2 * env "e")
      (b := 2 * env "f") (mul_ne_zero two_ne_zero hf)).congr fun x => ?_⟩
  simp [doubleSine, exprValue]

private theorem double_sine_roots_complex (E : HeadInterpretation ℂ) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.conditions (undefinedOnBranchCutsOf rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.body [doubleSine])
      rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.result rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.integrals := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hR := restrictedIntegrandHasValueAndPowers_complex E rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.conditions rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.body
    [doubleSine] [] [(doubleSine, .int 0)] (by simp)
  refine L.reduction_holds_of_factor_values_near (C := doubleSineRootFactor) (H := doubleSineRoot) (by decide) fun env hc t hF => ?_
  let W := fun x : ℂ => I.sin (2 * env "e" + 2 * env "f" * x)
  let U := fun x : ℂ => env "a" * I.sin (env "e" + env "f" * x)
  let V := fun x : ℂ => env "b" * I.cos (env "e" + env "f" * x)
  let Q := fun x => I.root (U x) 2 * I.root (V x) 2 * (I.root (W x) 2)⁻¹
  let k := env "a" * env "b" * (2 : ℂ)⁻¹
  have ha : env "a" ≠ 0 := by
    simpa [rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, I, P] using hc.1
  have hb : env "b" ≠ 0 := by
    simpa [rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, I, P] using hc.2.2
  have hk : k ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (inv_ne_zero two_ne_zero)
  have hProd : ∀ x, U x * V x = k * W x := by
    intro x
    change env "a" * Complex.sin (env "e" + env "f" * x) * (env "b" * Complex.cos (env "e" + env "f" * x)) =
      k * Complex.sin (2 * env "e" + 2 * env "f" * x)
    rw [show 2 * env "e" + 2 * env "f" * x = 2 * (env "e" + env "f" * x) by ring, Complex.sin_two_mul]
    dsimp [k]
    ring
  have hD : ∀ᶠ x in 𝓝 t, I.rootDefined (U x) 2 ∧ I.rootDefined (V x) 2 ∧ I.rootDefined (W x) 2 ∧ W x ≠ 0 := by
    filter_upwards [(hR env hc t hF).1, eventually_eventually_nhds.2 hF] with x hUV hx
    have hW := (hR env hc x hx).2.2 (doubleSine, .int 0) (by simp)
    simp only [exprValue, Int.cast_zero] at hW
    change P.powDefined (W x) 0 at hW
    have hW0 := L.pow.ne_zero _ _ hW
    have hWs : W x ∈ Complex.slitPlane := by
      have he := (definedWithPowers_undefinedOnBranchCutsOf_complex rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.body [doubleSine]).1
        ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hx.self_of_nhds)
      exact (he.2 doubleSine (by simp)).2
    simp only [rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, TermIsDefined, exprValue, Function.update_of_ne, Function.update_self,
      String.reduceEq, ne_eq, not_false_eq_true, true_and, Int.cast_ofNat] at hUV
    exact ⟨hUV.1, hUV.2, ⟨intValue_complex_two, .inl hWs⟩, hW0⟩
  obtain ⟨hu, hv, hw, hw0⟩ := hD.self_of_nhds
  obtain ⟨hu0, hv0⟩ := mul_ne_zero_iff.1 (hProd t ▸ mul_ne_zero hk hw0)
  have harg := FractionalPower.hasDerivAt_const_add_const_mul (env "e") (env "f") t
  have du := ((L.fn.sin _).comp t harg).const_mul (env "a")
  have dv := ((L.fn.cos _).comp t harg).const_mul (env "b")
  have dw := (L.fn.sin _).comp t (FractionalPower.hasDerivAt_const_add_const_mul (2 * env "e") (2 * env "f") t)
  have hQ : ContinuousAt Q t :=
    ((L.hasDerivAt_root_comp du hu hu0).1.continuousAt.mul (L.hasDerivAt_root_comp dv hv hv0).1.continuousAt).mul
      ((L.hasDerivAt_root_comp dw hw hw0).1.continuousAt.inv₀ (L.root_ne_zero hw hw0))
  have hSq : ∀ᶠ x in 𝓝 t, Q x ^ 2 = k := by
    filter_upwards [hD] with x ⟨hu, hv, hw, hz⟩
    dsimp [Q]
    rw [mul_pow, mul_pow, inv_pow, L.root_sq _ hu, L.root_sq _ hv, L.root_sq _ hw, hProd, mul_assoc, mul_inv_cancel₀ hz, mul_one]
  refine ⟨Q t, ?_⟩
  filter_upwards [hD, eventually_const_of_sq hQ hk hSq, eventually_eventually_nhds.2 hF] with x ⟨hu, hv, hw, hz⟩ hq hnear hx
  have hRw := (hR env hc x hnear).2.1
  change exprValue I P (Function.update env "x" x) _ = _ at hRw
  simp only [undefinedAtZerosOf] at hRw
  rw [hRw]
  simp only [doubleSineRootFactor, doubleSineRoot, doubleSine, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewriting, AllIntegrandsDefined,
    TermIsDefined, exprValue, Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true,
    true_and, and_true, Int.cast_ofNat, Int.reduceLT, forall_const, zpow_neg, zpow_one]
  refine ⟨hw, ⟨⟨hu, hv⟩, hw, L.root_ne_zero hw hz⟩, hq, ?_⟩
  change Q t * I.root (W x) 2 = I.root (U x) 2 * I.root (V x) 2
  rw [← hq]
  dsimp [Q]
  rw [mul_assoc, inv_mul_cancel₀ (L.root_ne_zero hw hz), mul_one]

def rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = f = 1`, `e = 0`, and `x = π/4`; the new radicand is `1`. -/
theorem rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.heads rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning, rubi04_01_00_01Rule011SqrtSinTimesSqrtCosRewritingAwayFromBranchCuts.heads])
    double_sine_cut_thin (.inl rfl) double_sine_roots_complex

end OSR.Rubi

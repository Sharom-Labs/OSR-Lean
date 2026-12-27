module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedRules067To085WithPowersOfCsc
public import OSR.Toolkit.CosecantReduction
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.RealRootSigns

@[expose] public section
noncomputable section

/-! # Rubi section 4.5.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) (W2 : CosecantRadicandNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.conditions rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.body rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.result rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.integrals := by
  refine L.reduction_holds_near_point (derivative% rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF hN ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "d" = d, env "n" = n at *
  obtain ⟨H1, Ho1, ⟨k1, hi1⟩, H2, H3, H4, H5⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp1 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + -1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))⁻¹) 1 (-1) H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := d * I.fn .csc (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * (d * I.fn .csc (e + f * x))) 1 1 H9 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : a - b ≠ 0 := fun h => H1 (by linear_combination (a + b) * h)
  have hn2 : a + b ≠ 0 := fun h => H1 (by linear_combination (a - b) * h)
  have hn3 : a ^ 2 - b ^ 2 ≠ 0 := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring]
    exact mul_ne_zero (hn1) (hn2)
  have hn4 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => W2.ne_zero a b e f x H4 hn3
      (L.fn.csc_ne _ H6)
      (hN.mono fun v hv => Eq.mp (congrArg (I.rootDefined · 2) (by ring)) hv.1.2)
          (by linear_combination 1 * h)
  have hn5 : a + b * I.fn .csc (e + f * x) ≠ 0 := fun h => hn4 (by linear_combination h)
  have hn7 : (k1 : 𝕜) ≠ 0 := fun h0 => Ho1.elim (fun Ho1' => O.combination _ _ _ _ 2 0 2
      (by decide) Ho1' Ho1' (by push_cast; linear_combination (-1) * h0)) (fun Ho1' =>
      (by norm_num : (-2 : 𝕜) ≠ 0) (by linear_combination h0 - (-2) * Ho1'))
  have hn8 : f * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2) = (f * (k1 : 𝕜)) / (2) by (field_simp <;> ring)]
    exact div_ne_zero (mul_ne_zero (H4) (hn7)) (by norm_num)
  have hn9 : 2 * d * ((k1 : 𝕜) / 2) ≠ 0 := by
    rw [show 2 * d * ((k1 : 𝕜) / 2) = d * (k1 : 𝕜) by (field_simp <;> ring)]
    exact mul_ne_zero (H5) (hn7)
  refine ⟨⟨⟨⟨H8, hp2.1⟩, H8, H8⟩, ⟨H8, H7⟩, (L.root_ne_zero H7 hn5)⟩, ⟨⟨⟨⟨⟨(L.fn.cot_of _
      (L.fn.csc_ne _ H6)), H8, H7⟩, H8, H9⟩, hn8⟩, hn9⟩, ⟨fun _ => FunctionHasDerivativeAt.cot L.fn (L.fn.cot_of _
      (L.fn.csc_ne _ H6)) rfl, fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl, fun _ => hn5⟩,
      fun _ => FunctionHasDerivativeAt.csc L.fn H8 rfl⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.root
      (a + b * I.fn .csc (e + f * x)) 2 * (a * (k1 : 𝕜) + 2 * a + b * I.fn .csc (e + f * x) *
      (k1 : 𝕜) + 3 * b * I.fn .csc (e + f * x)))) / ((k1 : 𝕜) * (a + b * I.fn .csc (e + f * x))))
      (L.fn.cot_sq_eq_csc_sq_sub_one (L.fn.csc_ne _ H6)) ?_
  have hs1 := L.root_sq _ H7
  refine eq_of_eq_add_mul_sub ((-(P.pow (d * I.fn .csc (e + f * x)) ((k1 : 𝕜) / 2) * I.fn .csc
      (e + f * x) * (a * I.fn .csc (e + f * x) * (k1 : 𝕜) + 2 * a * I.fn .csc
      (e + f * x) + b * I.fn .csc (e + f * x) ^ 2 * (k1 : 𝕜) + 3 * b * I.fn .csc
      (e + f * x) ^ 2 - b))) / ((k1 : 𝕜) * I.root (a + b * I.fn .csc (e + f * x)) 2 *
      (a + b * I.fn .csc (e + f * x)))) hs1 ?_
  have hx1 : I.fn .csc (e + f * x) ≠ 0 := (L.fn.csc_ne_zero H6)
  have hx2 : I.root (a + b * I.fn .csc (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H7 hn5)
  generalize I.fn .csc (e + f * x) = X1 at *
  generalize P.pow (d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.fn .cot (e + f * x) = X4 at *
  generalize eD1 : a + b * X1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_real : rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .real := rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.real .real .real

theorem rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_complex : rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi04_05_01_02Rule072SqrtOfLinearInCscTimesCscPowerReduction_holds_of_laws InterpretationLaws.complex .complex .complex

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_cosecant_root_split {A B s : ℝ} (hA : 0 ≤ A) (h : B = A * s) :
    √|B| = √A * √|s| := by
  rw [h, abs_mul, abs_of_nonneg hA, Real.sqrt_mul hA]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting with
    id := "integration.rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.int (-1))) (.var "osrIntegral1")
    integrals := [("osrIntegral1", (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2)))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm_holds_real : rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.1.2 hB
  have hD : d = (d * s⁻¹) * s := by field_simp
  have hE := real_cosecant_root_split hF.2.1.2 hD
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hd : √|d| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hc.2.2.2.2)).ne'
  refine ⟨abs_nonneg _, ⟨abs_nonneg _, hd⟩, ?_⟩
  rw [hC, hE]
  field_simp [hF.2.2]

/-- Real form using the absolute value of the new radicand. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm"
    result := .app2 .mul (.app2 .root (.app1 .abs (.var "d")) (.int 2)) (.var "osrIntegral1")
    integrals := [("osrIntegral1", (.pow (.app2 .root (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (.int 2)) (.int (-1))))]
    description := "Real cosecant rewriting using the absolute value of the new radicand" }

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm_holds_real : rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAbsoluteValueForm] at hc hF ⊢
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc hF ⊢
  simp only [AllIntegrandsDefined, assignmentWithIntegrals, TermIsDefined, exprValue,
    Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, ite_true, ite_false,
    L.pow.pow_neg_one, real_root_two, real_root_defined_two, real_interpretation_abs_eq,
    real_abs_defined, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.reduceLT, zpow_neg_one, mul_eq_zero, not_or, and_true, true_and, one_mul] at hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hs := L.fn.csc_ne _ hF.1.1
  rw [L.fn.csc_eq] at hF ⊢
  generalize FieldInterpretation.real.sin (e + f * x) = s at hs hF ⊢
  have hB : b + a * s = (a + b * s⁻¹) * s := by field_simp; ring
  have hC := real_cosecant_root_split hF.2.1.2 hB
  have hD : d = (d * s⁻¹) * s := by field_simp
  have hE := real_cosecant_root_split hF.1.2 hD
  have hs' : √|s| ≠ 0 := (Real.sqrt_pos.2 (abs_pos.2 hs)).ne'
  have hbn : √|b + a * s| ≠ 0 := by rw [hC]; exact mul_ne_zero hF.2.2 hs'
  refine ⟨⟨abs_nonneg _, fun _ => hbn⟩, abs_nonneg _, ?_⟩
  rw [hC, hE]
  field_simp [hF.2.2]

/-- Cosecant root rewriting on the domain of the new complex root. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting with
    id := "integration.rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant root rewriting off the new radicand's branch cut" }

/-- No additional heads are needed. -/
def rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.conditions rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.conditions F' rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.result rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hd : d ≠ 0 := by tauto
  have hsin := L.fn.csc_ne _ hF.1.1
  have hcsc : (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hsin
  have hderiv := FunctionHasDerivativeAt.csc L.fn hF.1.1 rfl
  have hbn := L.pow.ne_zero _ _ hz
  have hB := L.root_of_half _ _ 1 hz (by norm_num)
  have hbr := L.root_ne_zero hB hbn
  have han : a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    exact mul_ne_zero hbn (inv_ne_zero hsin)
  refine ⟨hB, ⟨⟨⟨hF.1.1, han, hderiv⟩, hF.1.2⟩, ⟨⟨hd, hF.1.1, hcsc, hderiv⟩, hF.2.1.2⟩, hbn, hB⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (e + f * x) = C
    generalize hW : b + a * s = W at hbn ⊢
    field_simp
    rw [← hW]
    ring
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (b + a * (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x)) 2 = B at hbr ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (d * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x)) 2 = D at hF ⊢
    have hD := hF.2.2
    field_simp

theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewriting] at hc
  simp only [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule071SqrtOfLinearInCscOverSqrtCscRewritingAwayFromBranchCuts]))

/-- Cosecant root rewriting on the domain of the new complex root. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting with
    id := "integration.rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))]
    description := "Cosecant root rewriting off the new radicand's branch cut" }

/-- No additional heads are needed. -/
def rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

private theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws {F' : Expr} (E : HeadInterpretation ℂ)
    (hB : RestrictedIntegrandHasValueAndPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.conditions rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.body F'
      [((.app2 .add (.var "b") (.app2 .mul (.var "a") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))), (.pow (.int 2) (.int (-1))))]) :
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.conditions F' rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.result rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting.integrals := by
  have L := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives hB _ (by rfl) (by decide) fun env hc x hN hz => ?_
  have hF := hN.self_of_nhds
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hz
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc hF hz ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f at *
  have hd : d ≠ 0 := by tauto
  have hsin := L.fn.csc_ne _ hF.1.1
  have hcsc : (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    exact inv_ne_zero hsin
  have hderiv := FunctionHasDerivativeAt.csc L.fn hF.1.1 rfl
  have hbn := L.pow.ne_zero _ _ hz
  have hB := L.root_of_half _ _ 1 hz (by norm_num)
  have hbr := L.root_ne_zero hB hbn
  have han : a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x) ≠ 0 := by
    rw [L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    exact mul_ne_zero hbn (inv_ne_zero hsin)
  refine ⟨⟨hB, hbr⟩, ⟨⟨⟨⟨hd, hF.1.1, hcsc, hderiv⟩, hF.1.2⟩, hbn, hB⟩, ⟨hF.1.1, han, hderiv⟩, hF.2.1.2⟩, ?_, ?_⟩
  · rw [L.fn.cot_eq, L.fn.csc_eq]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x) = s at hsin hbn ⊢
    rw [show a + b * s⁻¹ = (b + a * s) * s⁻¹ by field_simp; ring]
    generalize (FieldInterpretation.complex.withHeadInterpretation E).cos (e + f * x) = C
    generalize hW : b + a * s = W at hbn ⊢
    field_simp
    rw [← hW]
    ring
  · generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (b + a * (FieldInterpretation.complex.withHeadInterpretation E).sin (e + f * x)) 2 = B at hbr ⊢
    generalize (FieldInterpretation.complex.withHeadInterpretation E).root
      (a + b * (FieldInterpretation.complex.withHeadInterpretation E).fn .csc (e + f * x)) 2 = A at hF ⊢
    have hA := hF.2.2
    field_simp

theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.conditions rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.body rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ e he => ?_
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts] at hc
  slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewriting] at hc
  simp only [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨.of_forall fun _ => by slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts],
    (((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := env "e") (b := env "f")
        (by tauto)).const_mul (c := env "a") (by tauto)).const_add (env "b")).congr
      fun _ => by slope_values [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]⟩

/-- Instance: `a = 2`, `b = d = f = 1`, `e = π/2 − 1`, and `x = 1`.
The two source radicands are `3` and `1`, and the new radicand is `3`. -/
theorem rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts.heads])
    rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_branch_cuts_thin_complex (Or.inl rfl)
    fun E => rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts_holds_of_laws E
      (restrictedIntegrandHasValueAndPowers_complex E _ _ _ _ _ (by simp [rubi04_05_01_02Rule073SqrtCscOverSqrtOfLinearInCscRewritingAwayFromBranchCuts]))

end OSR.Rubi

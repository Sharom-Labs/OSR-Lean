module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_07_03.StatedRules001To024
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_07_03Rule009FunctionTimesTanPowerRewriting with
    id := "integration.rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app1 .abs (.var "c")) (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1))))] }

def rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = 1`, `m = 1/2`, `x = π/4`, and `u` is identically `1`. -/
theorem rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm_holds_real : rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  have L := InterpretationLaws.realWithHeads E
  have hm : ¬ ∃ j : ℤ, env "m" = j := by
    simpa only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, exprValue, Iff.not, FieldInterpretation.toInt?_eq] using hc.1.2
  have hc' : env "c" ≠ 0 := by
    simpa [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
  refine ⟨|env "c"| ^ env "m", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAbsoluteValueForm, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_neg, Int.cast_one, Int.reduceLT, forall_const, zpow_neg, zpow_one] at h ⊢
  set z := env "a" + env "b" * x
  have hp : 0 < env "c" * Real.tan z := h.2.2.resolve_right (fun h => hm h.2)
  have hs : Real.sin z ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero (right_ne_zero_of_mul hp.ne')
  have hc0 : Real.cos z ≠ 0 := L.fn.tan_ne z h.2.1
  have hN : 0 < |(I.fn .sec z)| := abs_pos.2 (by rw [L.fn.sec_eq]; exact inv_ne_zero hc0)
  have hD : 0 < |(I.fn .csc z)| := abs_pos.2 (by rw [L.fn.csc_eq]; exact inv_ne_zero hs)
  have hDom : I.fnDefined .csc z := hs
  have hNom : I.fnDefined .sec z := hc0
  refine ⟨⟨⟨h.1, ⟨hNom, trivial⟩, .inl hN⟩, ⟨⟨hDom, trivial⟩, .inl hD⟩,
    (Real.rpow_pos_of_pos hD _).ne'⟩, ⟨trivial, .inl (abs_pos.2 hc')⟩, rfl, ?_⟩
  have hEq : env "c" * Real.tan z = |env "c"| * (|(I.fn .sec z)| / |(I.fn .csc z)|) := by
    rw [← abs_of_pos hp, Real.tan_eq_sin_div_cos, L.fn.sec_eq, L.fn.csc_eq]
    simp only [abs_mul, abs_inv, div_eq_mul_inv, inv_inv]
    change _ = |env "c"| * (|Real.cos z|⁻¹ * |Real.sin z|)
    ring
  change |env "c"| ^ env "m" * ((I.ext.fn "u" [x]) *
    |(I.fn .sec z)| ^ env "m" * (|(I.fn .csc z)| ^ env "m")⁻¹) =
    (I.ext.fn "u" [x]) * (env "c" * Real.tan z) ^ env "m"
  rw [hEq, Real.mul_rpow (abs_nonneg _) (by positivity), Real.div_rpow hN.le hD.le]
  simp only [div_eq_mul_inv]
  ring

def rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm : CalculusRule :=
  { rubi04_07_03Rule010FunctionTimesCotPowerRewriting with
    id := "integration.rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm"
    result := .app2 .mul (.pow (.app1 .abs (.var "c")) (.var "m")) (.var "I1")
    integrals := [("I1", .app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app1 .abs (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app1 .abs (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1))))] }

def rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = 1`, `m = 1/2`, `x = π/4`, and `u` is identically `1`. -/
theorem rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm_holds_real : rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm.HoldsForAllExponentsWithHeads rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm.heads], fun E _ => ?_⟩
  let I := FieldInterpretation.real.withHeadInterpretation E
  refine (InterpretationLaws.realWithHeads E).reduction_holds_of_factor_values_near (by decide) fun env hc t _ => ?_
  have L := InterpretationLaws.realWithHeads E
  have hm : ¬ ∃ j : ℤ, env "m" = j := by
    simpa only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, exprValue, Iff.not, FieldInterpretation.toInt?_eq] using hc.1.2
  have hc' : env "c" ≠ 0 := by
    simpa [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
  refine ⟨|env "c"| ^ env "m", .of_forall fun x h => ?_⟩
  simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAbsoluteValueForm, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllIntegrandsDefined, TermIsDefined, exprValue,
    evalWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
    Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_neg, Int.cast_one, Int.reduceLT, forall_const, zpow_neg, zpow_one] at h ⊢
  set z := env "a" + env "b" * x
  have hp : 0 < env "c" * Real.cot z := h.2.2.resolve_right (fun h => hm h.2)
  change 0 < env "c" * I.fn .cot z at hp
  have hs : Real.sin z ≠ 0 := L.fn.cot_ne z h.2.1
  have hc0 : Real.cos z ≠ 0 := L.fn.cos_ne_zero_of_cot_ne_zero (right_ne_zero_of_mul hp.ne')
  have hN : 0 < |(I.fn .csc z)| := abs_pos.2 (by rw [L.fn.csc_eq]; exact inv_ne_zero hs)
  have hD : 0 < |(I.fn .sec z)| := abs_pos.2 (by rw [L.fn.sec_eq]; exact inv_ne_zero hc0)
  have hDom : I.fnDefined .sec z := hc0
  have hNom : I.fnDefined .csc z := hs
  refine ⟨⟨⟨h.1, ⟨hNom, trivial⟩, .inl hN⟩, ⟨⟨hDom, trivial⟩, .inl hD⟩,
    (Real.rpow_pos_of_pos hD _).ne'⟩, ⟨trivial, .inl (abs_pos.2 hc')⟩, rfl, ?_⟩
  have hEq : env "c" * (I.fn .cot z) = |env "c"| * (|(I.fn .csc z)| / |(I.fn .sec z)|) := by
    rw [← abs_of_pos hp, L.fn.cot_eq, L.fn.sec_eq, L.fn.csc_eq]
    simp only [abs_mul, abs_inv, div_eq_mul_inv, inv_inv]
    ring
  change |env "c"| ^ env "m" * ((I.ext.fn "u" [x]) *
    |(I.fn .csc z)| ^ env "m" * (|(I.fn .sec z)| ^ env "m")⁻¹) =
    (I.ext.fn "u" [x]) * (env "c" * (I.fn .cot z)) ^ env "m"
  rw [hEq, Real.mul_rpow (abs_nonneg _) (by positivity), Real.div_rpow hN.le hD.le]
  simp only [div_eq_mul_inv]
  ring

def rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_03Rule009FunctionTimesTanPowerRewriting with
    id := "integration.rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))] }

def rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = 1`, `m = 1/2`, `x = π/4`, and `u` is identically `1`. -/
theorem rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts_holds_complex : rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts.heads]) ?_ ?_
  · intro E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    have hc0 : env "c" ≠ 0 := by
      simpa [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
    have hb : env "b" ≠ 0 := by
      simpa [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.2
    simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hd : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (env "a" + env "b" * x) := hF.mono fun x h => by
        change TermIsDefined I (PowerExtension.complexWithHeads E) _ rubi04_07_03Rule009FunctionTimesTanPowerRewriting.body at h
        simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
          DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
          Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
          Bool.false_eq_true, false_and, false_or, true_and] at h
        exact L.fn.tan_ne _ h.2.1
      refine ⟨hd.mono fun x h => by simpa only [TermIsDefined, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, true_and] using h, ?_⟩
      exact ((hasNonzeroDerivativeNear_secant (a := env "a") hb hd).const_mul (c := env "c") hc0).congr fun x => by
        simp only [exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true]
    · have hd : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (env "a" + env "b" * x) := hF.mono fun x h => by
        change TermIsDefined I (PowerExtension.complexWithHeads E) _ rubi04_07_03Rule009FunctionTimesTanPowerRewriting.body at h
        simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
          DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
          Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
          Bool.false_eq_true, false_and, false_or, true_and] at h
        exact L.fn.sin_ne_zero_of_tan_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ h.2.2))
      refine ⟨hd.mono fun x h => by simpa only [TermIsDefined, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, true_and] using h, ?_⟩
      exact ((hasNonzeroDerivativeNear_cosecant (a := env "a") hb hd).const_mul (c := env "c") hc0).congr fun x => by
        simp only [exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true]
  · intro E _ env hc t hF
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let L := InterpretationLaws.complexWithHeads E
    have hc' : env "c" ≠ 0 := by
      simpa [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
    let X := fun v : ℂ => env "c" * I.tan (env "a" + env "b" * v)
    let Y := fun x : ℂ => env "c" * I.fn .csc (env "a" + env "b" * x)
    let Z := fun x : ℂ => env "c" * I.fn .sec (env "a" + env "b" * x)
    obtain ⟨h, hd⟩ := hF.self_of_nhds
    simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and] at h
    have hs : I.sin (env "a" + env "b" * t) ≠ 0 := L.fn.sin_ne_zero_of_tan_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ h.2.2))
    have hc0 : I.cos (env "a" + env "b" * t) ≠ 0 := L.fn.tan_ne _ h.2.1
    have dx : P.powDefined (X t) (env "m") := h.2.2
    have dz : P.powDefined (Z t) (env "m") := .inl (by
      simpa [exprValue, Z] using hd (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by simp [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts]))
    have dy : P.powDefined (Y t) (env "m") := .inl (by
      simpa [exprValue, Y] using hd (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by simp [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts]))
    have harg := FractionalPower.hasDerivAt_const_add_const_mul (env "a") (env "b") t
    have lS := HasLogarithmicDerivativeAt.of_deriv ((L.fn.sin _).comp t harg) hs
    have lC := HasLogarithmicDerivativeAt.of_deriv ((L.fn.cos _).comp t harg) hc0
    have lY := (HasLogarithmicDerivativeAt.const hc' t).mul (lS.inv)
    have lZ := (HasLogarithmicDerivativeAt.const hc' t).mul (lC.inv)
    have lY' : HasLogarithmicDerivativeAt Y _ t := lY.congr (.of_forall fun x => by
      dsimp [Y]
      rw [show I.fn .csc (env "a" + env "b" * x) = (I.sin (env "a" + env "b" * x))⁻¹ from L.fn.csc_eq _])
    have lZ' : HasLogarithmicDerivativeAt Z _ t := lZ.congr (.of_forall fun x => by
      dsimp [Z]
      rw [show I.fn .sec (env "a" + env "b" * x) = (I.cos (env "a" + env "b" * x))⁻¹ from L.fn.sec_eq _])
    have lX := ((HasLogarithmicDerivativeAt.const hc' t).mul (lZ'.mul lY'.inv)).congr (g := X) (.of_forall fun x => by
      dsimp [X, Y, Z]
      rw [show I.tan (env "a" + env "b" * x) =
        I.sin (env "a" + env "b" * x) * (I.cos (env "a" + env "b" * x))⁻¹ from L.fn.tan_eq _]
      rw [show I.fn .sec (env "a" + env "b" * x) = (I.cos (env "a" + env "b" * x))⁻¹ from L.fn.sec_eq _]
      rw [show I.fn .csc (env "a" + env "b" * x) = (I.sin (env "a" + env "b" * x))⁻¹ from L.fn.csc_eq _]
      simp only [mul_inv, inv_inv]
      field_simp [hc'])
    let φ := fun x => P.pow (X x) (env "m") * P.pow (Y x) (env "m") * (P.pow (Z x) (env "m"))⁻¹
    have hφ : HasDerivAt φ 0 t :=
      L.hasDerivAt_pow_mul_pow_div_pow_eq_zero lX lY' lZ' dx dy dz (by ring)
    refine ⟨fun _ => 0, φ, 0, ?_, by simpa using hasDerivAt_const t (0 : ℂ), hφ, ?_, ?_, ?_⟩
    · intro x z
      simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, exprValue, φ, X, Y, Z, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq,
        not_false_eq_true, ite_true, ite_false, zero_add, zpow_neg, zpow_one]
      rfl
    · change TermIsDefined I P (Function.update env "x" t) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1))))
      simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and, Int.reduceNeg, Int.reduceLT, forall_const]
      exact ⟨⟨h.1, hc0, dz⟩, ⟨hs, dy⟩, L.alg.ne_zero _ _ dy⟩
    · intro z
      simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and, and_true, ite_true, ite_false,
        Int.reduceNeg, Int.reduceLT, forall_const]
      exact ⟨⟨⟨h.2.1, dx⟩, ⟨hs, dy⟩⟩, ⟨hc0, dz⟩, L.alg.ne_zero _ _ dz⟩
    · simp only [rubi04_07_03Rule009FunctionTimesTanPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule009FunctionTimesTanPowerRewriting, exprValue, evalWithPowers, evalArgumentsWithPowers, Expr.args,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        zpow_neg, zpow_one, zero_add]
      change φ t * (I.ext.fn "u" [t] * P.pow (Z t) (env "m") * (P.pow (Y t) (env "m"))⁻¹) =
        I.ext.fn "u" [t] * P.pow (X t) (env "m")
      dsimp [φ]
      have hY := L.alg.ne_zero _ _ dy
      have hZ := L.alg.ne_zero _ _ dz
      have hY' : P.pow (Y t) (env "m") ≠ 0 := hY
      have hZ' : P.pow (Z t) (env "m") ≠ 0 := hZ
      field_simp [hY', hZ']

def rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts : CalculusRule :=
  { rubi04_07_03Rule010FunctionTimesCotPowerRewriting with
    id := "integration.rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts"
    offCutComplex := [(.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))), (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x")))))] }

def rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = 0`, `b = c = 1`, `m = 1/2`, `x = π/4`, and `u` is identically `1`. -/
theorem rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts_holds_complex : rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts.heads]) ?_ ?_
  · intro E
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let L := InterpretationLaws.complexWithHeads E
    refine branchCutsAreThin_of_varying_bases fun env hc t _ hF e he => ?_
    have hc0 : env "c" ≠ 0 := by
      simpa [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
    have hb : env "b" ≠ 0 := by
      simpa [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.2
    simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    · have hd : ∀ᶠ x in 𝓝 t, I.fnDefined .csc (env "a" + env "b" * x) := hF.mono fun x h => by
        change TermIsDefined I (PowerExtension.complexWithHeads E) _ rubi04_07_03Rule010FunctionTimesCotPowerRewriting.body at h
        simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
          DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
          Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
          Bool.false_eq_true, false_and, false_or, true_and] at h
        exact L.fn.cot_ne _ h.2.1
      refine ⟨hd.mono fun x h => by simpa only [TermIsDefined, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, true_and] using h, ?_⟩
      exact ((hasNonzeroDerivativeNear_cosecant (a := env "a") hb hd).const_mul (c := env "c") hc0).congr fun x => by
        simp only [exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true]
    · have hd : ∀ᶠ x in 𝓝 t, I.fnDefined .sec (env "a" + env "b" * x) := hF.mono fun x h => by
        change TermIsDefined I (PowerExtension.complexWithHeads E) _ rubi04_07_03Rule010FunctionTimesCotPowerRewriting.body at h
        simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
          DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
          Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
          Bool.false_eq_true, false_and, false_or, true_and] at h
        exact L.fn.cos_ne_zero_of_cot_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ h.2.2))
      refine ⟨hd.mono fun x h => by simpa only [TermIsDefined, exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, true_and] using h, ?_⟩
      exact ((hasNonzeroDerivativeNear_secant (a := env "a") hb hd).const_mul (c := env "c") hc0).congr fun x => by
        simp only [exprValue, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true]
  · intro E _ env hc t hF
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let L := InterpretationLaws.complexWithHeads E
    have hc' : env "c" ≠ 0 := by
      simpa [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue] using hc.2.1
    let X := fun v : ℂ => env "c" * I.fn .cot (env "a" + env "b" * v)
    let Y := fun x : ℂ => env "c" * I.fn .sec (env "a" + env "b" * x)
    let Z := fun x : ℂ => env "c" * I.fn .csc (env "a" + env "b" * x)
    obtain ⟨h, hd⟩ := hF.self_of_nhds
    simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and] at h
    have hs : I.sin (env "a" + env "b" * t) ≠ 0 := L.fn.cot_ne _ h.2.1
    have hc0 : I.cos (env "a" + env "b" * t) ≠ 0 := L.fn.cos_ne_zero_of_cot_ne_zero (right_ne_zero_of_mul (L.pow.ne_zero _ _ h.2.2))
    have dx : P.powDefined (X t) (env "m") := h.2.2
    have dz : P.powDefined (Z t) (env "m") := .inl (by
      simpa [exprValue, Z] using hd (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by simp [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts]))
    have dy : P.powDefined (Y t) (env "m") := .inl (by
      simpa [exprValue, Y] using hd (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (by simp [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts]))
    have harg := FractionalPower.hasDerivAt_const_add_const_mul (env "a") (env "b") t
    have lS := HasLogarithmicDerivativeAt.of_deriv ((L.fn.sin _).comp t harg) hs
    have lC := HasLogarithmicDerivativeAt.of_deriv ((L.fn.cos _).comp t harg) hc0
    have lY := (HasLogarithmicDerivativeAt.const hc' t).mul (lC.inv)
    have lZ := (HasLogarithmicDerivativeAt.const hc' t).mul (lS.inv)
    have lY' : HasLogarithmicDerivativeAt Y _ t := lY.congr (.of_forall fun x => by
      dsimp [Y]
      rw [show I.fn .sec (env "a" + env "b" * x) = (I.cos (env "a" + env "b" * x))⁻¹ from L.fn.sec_eq _])
    have lZ' : HasLogarithmicDerivativeAt Z _ t := lZ.congr (.of_forall fun x => by
      dsimp [Z]
      rw [show I.fn .csc (env "a" + env "b" * x) = (I.sin (env "a" + env "b" * x))⁻¹ from L.fn.csc_eq _])
    have lX := ((HasLogarithmicDerivativeAt.const hc' t).mul (lZ'.mul lY'.inv)).congr (g := X) (.of_forall fun x => by
      dsimp [X, Y, Z]
      rw [show I.fn .cot (env "a" + env "b" * x) =
        I.cos (env "a" + env "b" * x) * (I.sin (env "a" + env "b" * x))⁻¹ from L.fn.cot_eq _]
      rw [show I.fn .sec (env "a" + env "b" * x) = (I.cos (env "a" + env "b" * x))⁻¹ from L.fn.sec_eq _]
      rw [show I.fn .csc (env "a" + env "b" * x) = (I.sin (env "a" + env "b" * x))⁻¹ from L.fn.csc_eq _]
      simp only [mul_inv, inv_inv]
      field_simp [hc'])
    let φ := fun x => P.pow (X x) (env "m") * P.pow (Y x) (env "m") * (P.pow (Z x) (env "m"))⁻¹
    have hφ : HasDerivAt φ 0 t :=
      L.hasDerivAt_pow_mul_pow_div_pow_eq_zero lX lY' lZ' dx dy dz (by ring)
    refine ⟨fun _ => 0, φ, 0, ?_, by simpa using hasDerivAt_const t (0 : ℂ), hφ, ?_, ?_, ?_⟩
    · intro x z
      simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, exprValue, φ, X, Y, Z, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq,
        not_false_eq_true, ite_true, ite_false, zero_add, zpow_neg, zpow_one]
      rfl
    · change TermIsDefined I P (Function.update env "x" t) (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "c") (.app1 .csc (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m"))) (.pow (.pow (.app2 .mul (.var "c") (.app1 .sec (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))))) (.var "m")) (.int (-1))))
      simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and, Int.reduceNeg, Int.reduceLT, forall_const]
      exact ⟨⟨h.1, hs, dz⟩, ⟨hc0, dy⟩, L.alg.ne_zero _ _ dy⟩
    · intro z
      simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers,
        DefinedArgumentsWithPowers, evalArgumentsWithPowers, Expr.args, Expr.closed,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        Bool.false_eq_true, false_and, false_or, true_and, and_true, ite_true, ite_false,
        Int.reduceNeg, Int.reduceLT, forall_const]
      exact ⟨⟨⟨h.2.1, dx⟩, ⟨hc0, dy⟩⟩, ⟨hs, dz⟩, L.alg.ne_zero _ _ dz⟩
    · simp only [rubi04_07_03Rule010FunctionTimesCotPowerRewritingAwayFromBranchCuts, rubi04_07_03Rule010FunctionTimesCotPowerRewriting, exprValue, evalWithPowers, evalArgumentsWithPowers, Expr.args,
        Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
        zpow_neg, zpow_one, zero_add]
      change φ t * (I.ext.fn "u" [t] * P.pow (Z t) (env "m") * (P.pow (Y t) (env "m"))⁻¹) =
        I.ext.fn "u" [t] * P.pow (X t) (env "m")
      dsimp [φ]
      have hY := L.alg.ne_zero _ _ dy
      have hZ := L.alg.ne_zero _ _ dz
      have hY' : P.pow (Y t) (env "m") ≠ 0 := hY
      have hZ' : P.pow (Z t) (env "m") ≠ 0 := hZ
      field_simp [hY', hZ']

end OSR.Rubi

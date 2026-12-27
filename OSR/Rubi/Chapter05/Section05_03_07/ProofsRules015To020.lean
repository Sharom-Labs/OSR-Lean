module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_07.StatedRules001To064
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRule018XPowerTimesArccotOfQuotientOfXBySqrtQuadraticBinomialReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules001To002WithArccotOrArctanOfBinomialByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules005To012OfArctanOrArccotOfBinomial -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules016To017WithPowersOfXByReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules019To021WithPowersOfQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Rubi.Chapter05.Section05_03_07.ProofsRules022To025OfPowersOfArctanOrArccotOfXOverSqrtQuadraticBinomial -- shake: keep (proof discovery)
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.7: `arctan(c x/√(a - c² x²))` with a logarithm in the result -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivative of `w = c x/√(a + b x²)`. -/
theorem Section05_03_07.hasDerivAt_linear_div_sqrt_quadratic [CharZero 𝕜] (L : InterpretationLaws I P) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0) :
    HasDerivAt (fun v => c * v * (I.root (a + b * v ^ 2) 2)⁻¹)
      ((1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2) * (c * (I.root (a + b * t ^ 2) 2)⁻¹)) t := by
  have h2 := L.root_sq _ hr
  have u0 : a + b * t ^ 2 ≠ 0 := fun h => r0 (pow_eq_zero_iff two_ne_zero |>.1 (h2.trans h))
  have sU : HasLogarithmicDerivativeAt (fun v => a + b * v ^ 2) (2 * b * t * (a + b * t ^ 2)⁻¹) t :=
    ⟨u0, (((hasDerivAt_pow 2 t).const_mul b).const_add a).congr_deriv (by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      generalize a + b * t ^ 2 = u at u0 ⊢
      field_simp)⟩
  have hw : HasDerivAt (fun v => c * v) c t := by simpa using (hasDerivAt_id' t).const_mul c
  refine (hw.fun_mul (sU.root L hr).inv.2).congr_deriv ?_
  beta_reduce
  generalize I.root (a + b * t ^ 2) 2 = r at *
  rw [← h2]
  obtain rfl : b = -c ^ 2 := by linear_combination hb
  field_simp

theorem Section05_03_07.hasDerivAt_arctan_linear_div_sqrt_quadratic [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0)
    (h : I.arctanDefined (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)) :
    HasDerivAt (fun v => I.arctan (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)) (c * (I.root (a + b * t ^ 2) 2)⁻¹) t :=
  ((A.arctan _ h).comp t (hasDerivAt_linear_div_sqrt_quadratic L hb hr r0)).congr_deriv (by
    have h1 := A.ne _ h
    generalize 1 + (c * t * (I.root (a + b * t ^ 2) 2)⁻¹) ^ 2 = z at h1 ⊢
    field_simp)

theorem Section05_03_07.hasDerivAt_arccot_linear_div_sqrt_quadratic [CharZero 𝕜] (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {a b c t : 𝕜} (hb : b + c ^ 2 = 0)
    (hr : I.rootDefined (a + b * t ^ 2) 2) (r0 : ¬I.root (a + b * t ^ 2) 2 = 0)
    (w0 : ¬c * t * (I.root (a + b * t ^ 2) 2)⁻¹ = 0) (h : I.arctanDefined (c * t * (I.root (a + b * t ^ 2) 2)⁻¹)⁻¹) :
    HasDerivAt (fun v => I.arctan (c * v * (I.root (a + b * v ^ 2) 2)⁻¹)⁻¹) (-c * (I.root (a + b * t ^ 2) 2)⁻¹) t :=
  ((A.arctan _ h).comp t ((hasDerivAt_linear_div_sqrt_quadratic L hb hr r0).fun_inv w0)).congr_deriv (by
    have h1 := A.ne _ h
    generalize c * t * (I.root (a + b * t ^ 2) 2)⁻¹ = w at *
    generalize (I.root (a + b * t ^ 2) 2)⁻¹ = s
    have h2 : 1 + w ^ 2 ≠ 0 := fun h => h1 (by
      have : w ^ 2 = -1 := by linear_combination h
      rw [inv_pow, this]
      norm_num)
    rw [show 1 + w⁻¹ ^ 2 = (1 + w ^ 2) * (w ^ 2)⁻¹ by field_simp; ring]
    generalize 1 + w ^ 2 = z at h2 ⊢
    field_simp)

end

/-- `ln|x|` for `ln(x)`. -/
def rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm : CalculusRule := {rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction with
  id := rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.id ++ "RealForm"
  result := .app2 .add (.app2 .mul (.app1 .arctan (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.app1 .ln (.app1 .abs (.var "x"))))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "I1"))
  integrals := [("I1", .app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))]}

/-- The heads `rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm` uses. -/
def rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads : List HeadSemantics := []

/-- `ln|u|` for `ln(u)`. -/
def rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm : CalculusRule := {rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm with
  id := rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.id ++ "RealForm"
  result := .app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.app1 .ln (.app1 .abs (.app1 .arctan
    (.pow (.app2 .mul (.app2 .mul (.var "c") (.var "x"))
    (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))) (.int (-1))))))}

/-- The heads `rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm` uses. -/
def rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm.heads : List HeadSemantics := []

theorem rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReductionRealForm, rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  obtain ⟨⟨⟨hr, r0⟩, hA⟩, x0⟩ := ht
  have hY := Section05_03_07.hasDerivAt_arctan_linear_div_sqrt_quadratic L A hc hr r0 hA
  have hl := (IsLogarithmOn.real_ln_abs E).deriv t x0
  have DL := (ln_defined_abs_real E t).2 x0
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨⟨abs_defined_real _ _, DL⟩, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hA⟩, abs_defined_real _ _, DL⟩

theorem rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.conditions
    rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.body rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun env hc t hF => by
      read_rule
      exact ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads])
    (fun E _ => rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule015ArctanOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨⟨hr, r0⟩, hA⟩, x0⟩, sx, _⟩ := ht
  have hY := Section05_03_07.hasDerivAt_arctan_linear_div_sqrt_quadratic L A hc hr r0 hA
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).deriv t sx
  have DL := sx
  refine ⟨_, fun _ => -1 * env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨DL, hr, r0⟩
  · exact ⟨⟨⟨hr, r0⟩, hA⟩, DL⟩

theorem rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.conditions
    rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.body rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun env hc t hF => by
      read_rule
      exact ⟨fun _ => 1, .of_forall fun v => ⟨hasDerivAt_id' v, one_ne_zero⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction.heads])
    (fun E _ => rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_07Rule016ArccotOfQuotientOfXBySqrtQuadraticBinomialOverXReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, x0⟩, sx, _⟩ := ht
  have hY := Section05_03_07.hasDerivAt_arccot_linear_div_sqrt_quadratic L A hc hr r0 w0 hA
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).deriv t sx
  have DL := sx
  refine ⟨_, fun _ => env "c", _, fun v z => rfl, hY.fun_mul hl, hasDerivAt_const _ _, ?_, ?_, by
    ring⟩
  · exact ⟨DL, hr, r0⟩
  · exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, DL⟩

theorem rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm.heads rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_
  simp only [rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedFormRealForm, rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  obtain ⟨⟨_, HA⟩, hy⟩ := hF.self_of_nhds
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
  have hY := (IsLogarithmOn.real_ln_abs E).comp (Section05_03_07.hasDerivAt_arccot_linear_div_sqrt_quadratic L A hb hr r0 w0 hA) (right_ne_zero_of_mul hy)
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (-1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (FieldInterpretation.real.withHeadInterpretation E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨_, HA⟩, hy⟩ := hv
    exact ⟨c0, ⟨HA, abs_defined_real _ _⟩, (ln_defined_abs_real _ _).2 (right_ne_zero_of_mul hy)⟩

theorem rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions
    rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan_sqrt (cs := rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun env hc t hF => by
      simp only [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * v ^ 2) 2)⁻¹,
        hF.mono fun v hv => ?_⟩
      obtain ⟨⟨⟨_, HA⟩, hy⟩, hs⟩ := hv
      obtain ⟨⟨hr, r0⟩, hA⟩ := HA
      exact ⟨⟨⟨hr, r0⟩, hA⟩, Section05_03_07.hasDerivAt_arctan_linear_div_sqrt_quadratic (I := complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) hc.1 hr r0 hs,
        mul_ne_zero hc.2 (inv_ne_zero r0)⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads]) (fun E _ => rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi05_03_07Rule019OneOverProductOfSqrtQuadraticBinomialAndArctanOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hF.self_of_nhds
  obtain ⟨⟨hr, r0⟩, hA⟩ := HA
  have hY := (IsLogarithmOn.complex_away_from_log_cut E).comp (Section05_03_07.hasDerivAt_arctan_linear_div_sqrt_quadratic L A hb hr r0 hA) sy
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hv
    exact ⟨c0, HA, sy⟩

theorem rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions
    rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.body rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_arctan_sqrt_inv (cs := rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.conditions) (a := "a") (b := "b") (c := "c") (by decide) (by decide)
    (by decide) (fun env h => by
      have H := h (.eq (.app2 .add (.var "b") (.pow (.var "c") (.int 2))) (.int 0)) (by simp [rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm])
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, (PowerDerivativeLaws.complexWithHeads E).pow_two] using H) (by decide))
    fun env hc t hF => by
      simp only [rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
      read_rule at hc hF ⊢
      refine ⟨fun v => -env "c" * ((FieldInterpretation.complex.withHeadInterpretation E).root (env "a" + env "b" * v ^ 2) 2)⁻¹,
        hF.mono fun v hv => ?_⟩
      obtain ⟨⟨⟨_, HA⟩, hy⟩, hs⟩ := hv
      obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
      exact ⟨⟨⟨⟨hr, r0⟩, w0⟩, hA⟩, Section05_03_07.hasDerivAt_arccot_linear_div_sqrt_quadratic (I := complexAwayFromLogCut E) (InterpretationLaws.complex_away_from_log_cut E) (ArctanDerivativeLaws.complex_away_from_log_cut E) hc.1 hr r0 w0 hs,
        mul_ne_zero (neg_ne_zero.2 hc.2) (inv_ne_zero r0)⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm.heads]) (fun E _ => rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm_branch_cuts_thin_complex E)
    fun E _ env hc t hF => ?_
  simp only [rubi05_03_07Rule020OneOverProductOfSqrtQuadraticBinomialAndArccotOfQuotientOfXBySqrtQuadraticBinomialClosedForm, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, c0⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hF.self_of_nhds
  obtain ⟨⟨⟨hr, r0⟩, w0⟩, hA⟩ := HA
  have hY := (IsLogarithmOn.complex_away_from_log_cut E).comp (Section05_03_07.hasDerivAt_arccot_linear_div_sqrt_quadratic L A hb hr r0 w0 hA) sy
  have y0 := right_ne_zero_of_mul hy
  refine ⟨_, _, hY.const_mul (-1 * (env "c")⁻¹), ?_, hF.mono fun v hv => ⟨?_, rfl⟩⟩
  · clear hY
    beta_reduce
    generalize (complexAwayFromLogCut E).root (env "a" + env "b" * t ^ 2) 2 = r at *
    field_simp
  · obtain ⟨⟨⟨_, HA⟩, hy⟩, sy, _⟩ := hv
    exact ⟨c0, HA, sy⟩

end OSR.Rubi

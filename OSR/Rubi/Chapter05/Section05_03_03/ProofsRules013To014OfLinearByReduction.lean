module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_03.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.3: `(a + b arctan(c xⁿ))/(d + e x)`, by parts with `ln(d + e x)` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem Section05_03_03.pow_two_mul (L : InterpretationLaws I P) {n t : 𝕜} (h : P.powDefined t n) :
    P.powDefined t (2 * n) ∧ P.pow t (2 * n) = P.pow t n ^ 2 := by
  have h1 := L.alg.mul_int t n 2 h
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at h1
  exact ⟨h1.1, h1.2.trans (by norm_cast)⟩

theorem Section05_03_03.hasDerivAt_mul_pow (L : InterpretationLaws I P) {c n t : 𝕜} (h : P.powDefined t n) :
    HasDerivAt (fun v => c * P.pow v n) (c * (n * P.pow t (n + -1))) t :=
  ((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr h)).const_mul c).congr_deriv (by ring)

theorem Section05_03_03.hasDerivAt_arctan_const_mul_pow (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {c n t : 𝕜} (h : P.powDefined t n)
    (hA : I.arctanDefined (c * P.pow t n)) :
    1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * P.pow v n))
      (c * n * P.pow t (n + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹) t := by
  rw [(pow_two_mul L h).2, ← mul_pow]
  exact ⟨A.ne _ hA, ((A.arctan _ hA).comp t (hasDerivAt_mul_pow L h)).congr_deriv (by ring)⟩

theorem Section05_03_03.hasDerivAt_arccot_const_mul_pow (L : InterpretationLaws I P) (A : ArctanDerivativeLaws I) {c n t : 𝕜} (h : P.powDefined t n)
    (w0 : ¬c * P.pow t n = 0) (hA : I.arctanDefined (c * P.pow t n)⁻¹) :
    1 + c ^ 2 * P.pow t (2 * n) ≠ 0 ∧ HasDerivAt (fun v => I.arctan (c * P.pow v n)⁻¹)
      (-(c * n * P.pow t (n + -1) * (1 + c ^ 2 * P.pow t (2 * n))⁻¹)) t := by
  rw [(pow_two_mul L h).2, ← mul_pow]
  have h1 := A.ne _ hA
  have h2 : 1 + (c * P.pow t n) ^ 2 ≠ 0 := fun h => h1 (by
    have : (c * P.pow t n) ^ 2 = -1 := by linear_combination h
    rw [inv_pow, this]
    norm_num)
  refine ⟨h2, ((A.arctan _ hA).comp t ((hasDerivAt_mul_pow L h).fun_inv w0)).congr_deriv ?_⟩
  generalize P.pow t (n + -1) = q
  generalize c * P.pow t n = w at *
  rw [show 1 + w⁻¹ ^ 2 = (1 + w ^ 2) * (w ^ 2)⁻¹ by field_simp; ring]
  generalize 1 + w ^ 2 = z at h2 ⊢
  field_simp

theorem Section05_03_03.hasDerivAt_linear (d e t : 𝕜) : HasDerivAt (fun v => d + e * v) e t := by
  simpa using ((hasDerivAt_id' t).const_mul e).const_add d

end

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm : CalculusRule := {rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction with
  id := rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2
    .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul
    (.int (-1)) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n"))
    (.pow (.var "e") (.int (-1)))) (.var "I1"))))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm` uses. -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm.heads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionRealForm, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  obtain ⟨⟨hp, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arctan_const_mul_pow L A (c := env "c") hp hA
  have hl := (IsLogarithmOn.real_ln_abs E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExtension.realWithHeads E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.conditions
    rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.body rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction] at h1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule at h1 ⊢
    simp [h0])
    fun env hc t hF => by
      simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨Section05_03_03.hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.heads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction.heads])
    (fun E _ => rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨hp, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arctan_const_mul_pow L A (c := env "c") hp hA
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (powerAwayFromLogCut E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * (env "b" * env "c" * env "n" * (env "e")⁻¹), _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm : CalculusRule := {rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy with
  id := rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.app2
    .mul (.var "c") (.pow (.var "x") (.var "n"))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul
    (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.var "n"))
    (.pow (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm` uses. -/
def rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm.heads : List HeadSemantics := []

theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm.heads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopyRealForm, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  obtain ⟨⟨hp, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arctan_const_mul_pow L A (c := env "c") hp hA
  have hl := (IsLogarithmOn.real_ln_abs E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExtension.realWithHeads E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.conditions
    rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.body rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy] at h1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule at h1 ⊢
    simp [h0])
    fun env hc t hF => by
      simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨Section05_03_03.hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.heads rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy.heads])
    (fun E _ => rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule013LinearInArctanOfXPowerOverLinearReductionListCopy, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨hp, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arctan_const_mul_pow L A (c := env "c") hp hA
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (powerAwayFromLogCut E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => -1 * env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨hp, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

/-- `ln|d + e x|` for `ln(d + e x)`. -/
def rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm : CalculusRule := {rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction with
  id := rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.id ++ "RealForm"
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul
    (.var "e") (.var "x"))))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctan (.pow
    (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))) (.int (-1))))))) (.pow (.var "e") (.int
    (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.var "c")) (.var "n")) (.pow
    (.var "e") (.int (-1)))) (.var "I1")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.var "x") (.app2 .add (.var "n") (.app2 .mul (.int (-1))
    (.int 1)))) (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))))
    (.pow (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.app2 .mul
    (.int 2) (.var "n"))))) (.int (-1)))))]}

/-- The heads `rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm` uses. -/
def rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm.heads : List HeadSemantics := []

theorem rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm.heads rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReductionRealForm, rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.realWithHeads E
  have A := ArctanDerivativeLaws.real_with_heads E
  obtain ⟨⟨⟨hp, w0⟩, hA⟩, u0⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arccot_const_mul_pow L A (c := env "c") hp w0 hA
  have hl := (IsLogarithmOn.real_ln_abs E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) u0
  have hp1 : (PowerExtension.realWithHeads E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℝ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], ⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨⟨abs_defined_real _ _, (ln_defined_abs_real E _).2 u0⟩, ⟨⟨hp, w0⟩, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℝ)]
  field_simp
  ring

theorem rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.conditions
    rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.body rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.offCutComplex :=
  branchCutsAreThin_cons_of_deriv (branchCutsAreThin_of_parameter_ne_zero_or_mem_slitPlane "c" (branchCutsAreThin_of_moves (by decide)) fun env h0 _ v hv e he => by
    obtain rfl := List.mem_singleton.1 he
    have L := InterpretationLaws.complexWithHeads E
    refine ⟨definedWithPowers_one_add_sq ((definedWithPowers_of_containsSubterm _ (by decide)).1 hv), ?_⟩
    have h1 := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction] at h1
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule at h1 ⊢
    exact absurd (by rw [h0, zero_mul]) h1.1.1.2)
    fun env hc t hF => by
      simp only [rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction] at hc
      read_rule at hc ⊢
      exact ⟨fun _ => env "e", .of_forall fun v => ⟨Section05_03_03.hasDerivAt_linear _ _ _, hc.1⟩⟩

/-- Off the branch cuts of `arctan` and of the logarithm in the result. -/
theorem rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.heads rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction.heads])
    (fun E _ => rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction_branch_cuts_thin_complex E) fun E _ env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi05_03_03Rule014LinearInArccotOfXPowerOverLinearReduction, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨e0, _⟩ := hc
  have L := InterpretationLaws.complex_away_from_log_cut E
  have A := ArctanDerivativeLaws.complex_away_from_log_cut E
  obtain ⟨⟨⟨⟨hp, w0⟩, hA⟩, u0⟩, su, _⟩ := ht
  obtain ⟨z0, dA⟩ := Section05_03_03.hasDerivAt_arccot_const_mul_pow L A (c := env "c") hp w0 hA
  have hl := (IsLogarithmOn.complex_away_from_log_cut E).comp (Section05_03_03.hasDerivAt_linear (env "d") (env "e") t) su
  have hp1 : (powerAwayFromLogCut E).powDefined t (env "n" + -1) := by
    have h1 := L.pow.shift_defined _ _ (-1) hp
    rwa [show env "n" + ((-1 : ℤ) : ℂ) = env "n" + -1 by push_cast; ring] at h1
  refine ⟨_, fun _ => env "b" * env "c" * env "n" * (env "e")⁻¹, _, fun v z => by ring,
    (hl.fun_mul ((dA.const_mul (env "b")).const_add (env "a"))).mul_const (env "e")⁻¹, hasDerivAt_const _ _,
    ⟨⟨by rwa [mul_one], su⟩, .inr (Section05_03_03.pow_two_mul L hp).1, z0⟩, ⟨⟨⟨su, ⟨⟨hp, w0⟩, hA⟩⟩, e0⟩, e0⟩, ?_⟩
  beta_reduce
  rw [mul_one (-1 : ℂ)]
  field_simp
  ring

end OSR.Rubi

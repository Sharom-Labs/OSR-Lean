module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_05_02.StatedRules001To032
public import OSR.Toolkit.ExponentialInverseHyperbolic
public import OSR.Toolkit.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.InverseHyperbolicSecantFunctions
import OSR.Toolkit.LocallyConstantPowers
import OSR.Toolkit.LogAbs
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionPowers

@[expose] public section
noncomputable section

/-! # Rubi section 7.5.2: integration by parts of the exponential of the inverse hyperbolic secant -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The sum of `x exp(arccosh(1/(a x)))` and `ln(x)/a` for a function `l` with the derivative `1/x`. -/
theorem Section07_05_02.hasDerivAt_mul_exp_arcsech_add_log (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) {a t : 𝕜} {l : 𝕜 → 𝕜} (hl : HasDerivAt l t⁻¹ t)
    (hN : ∀ᶠ v in 𝓝 t, a * v ≠ 0 ∧ I.fnDefined .arccosh (a * v)⁻¹) :
    (I.rootDefined ((1 + -(a * t)) * (1 + a * t)⁻¹) 2 ∧ a ≠ 0 ∧ t ≠ 0 ∧ 1 + -(a * t) ≠ 0 ∧ 1 + a * t ≠ 0) ∧
      HasDerivAt (fun v => v * I.exp (I.fn .arccosh (a * v)⁻¹) + l v * a⁻¹)
        (I.exp (I.fn .arccosh (a * t)⁻¹) - a⁻¹ * ((t * (1 + -(a * t)))⁻¹ * I.root ((1 + -(a * t)) * (1 + a * t)⁻¹) 2)) t := by
  obtain ⟨u0, hf⟩ := hN.self_of_nhds
  have a0 := left_ne_zero_of_mul u0
  have t0 := right_ne_zero_of_mul u0
  have hu : ∀ v, HasDerivAt (fun v => a * v) a v := fun v => by simpa using (hasDerivAt_id' v).const_mul a
  obtain ⟨h, hE, -⟩ := X.hasDerivAt_exp_arccosh_inv L.fn hc' ic R S (hu t) (hN.mono fun v hv => ⟨hv.1, hv.2, _, a0, hu v⟩)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  refine ⟨⟨r1.1, a0, t0, h.minus.2, h.plus.2⟩, (((hasDerivAt_id' t).fun_mul hE).fun_add (hl.mul_const a⁻¹)).congr_deriv ?_⟩
  have q0 := R.ne _ h.plus
  have q1 := R.ne _ h.minus
  have q2 := R.sq _ h.minus
  have m0 := h.minus.2
  rw [r2]
  generalize I.exp _ = Y
  rw [← q2] at m0
  rw [show (t * (1 + -(a * t)))⁻¹ = (t * I.root (1 + -(a * t)) 2 ^ 2)⁻¹ by rw [q2]]
  generalize I.root (1 + -(a * t)) 2 = p at *
  generalize I.root (1 + a * t) 2 = q at *
  field_simp
  ring

/-- Off the branch cut of `ln(x)`. -/
theorem rubi07_05_02Rule019ExpOfArcsechReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule019ExpOfArcsechReduction.heads rubi07_05_02Rule019ExpOfArcsechReduction .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_one_integral_reduction_off_cuts (n := "I1") ⟨rfl, rfl, rfl, rfl⟩ rfl (by simp [AllHeadsHaveMeaning, rubi07_05_02Rule019ExpOfArcsechReduction.heads])
    (fun E => branchCutsAreThin_of_moves (by decide)) fun E _ env hc t hF => ?_
  simp only [rubi07_05_02Rule019ExpOfArcsechReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hF ⊢
  read_rule at hF ⊢
  have sx := hF.self_of_nhds.2
  have L := InterpretationLaws.complexWithHeads E
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, hA⟩ := Section07_05_02.hasDerivAt_mul_exp_arcsech_add_log L (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E)
    (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (Complex.hasDerivAt_log sx) (hF.mono fun v hv => hv.1)
  have ht := hF.self_of_nhds.1
  have x0 := Complex.slitPlane_ne_zero sx
  have e1 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  simp only [one_mul, e1]
  refine ⟨_, fun _ => (env "a")⁻¹, _, fun v z => rfl, hA, hasDerivAt_const _ _, ?_, ?_, by ring⟩
  all_goals
    try simp only [mul_ne_zero_iff]
    tauto

/-- `rubi07_05_02Rule019ExpOfArcsechReduction` over ℝ, with `ln|x|`. -/
def rubi07_05_02Rule019ExpOfArcsechReductionRealForm : CalculusRule := {rubi07_05_02Rule019ExpOfArcsechReduction with
  id := rubi07_05_02Rule019ExpOfArcsechReduction.id ++ "RealForm"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .mul (.var "x") (.app1 .exp (.app1 .arccosh (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))))))
    (.app2 .mul (.app1 .ln (.app1 .abs (.var "x"))) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "a") (.int (-1)))) (.var "I1")))}

/-- The heads `rubi07_05_02Rule019ExpOfArcsechReductionRealForm` uses. -/
def rubi07_05_02Rule019ExpOfArcsechReductionRealForm.heads : List HeadSemantics := []

theorem rubi07_05_02Rule019ExpOfArcsechReductionRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule019ExpOfArcsechReductionRealForm.heads rubi07_05_02Rule019ExpOfArcsechReductionRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule019ExpOfArcsechReductionRealForm.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.realWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have L := InterpretationLaws.realWithHeads E
  simp only [rubi07_05_02Rule019ExpOfArcsechReductionRealForm, rubi07_05_02Rule019ExpOfArcsechReduction] at hF ⊢
  read_rule at hF ⊢
  have ht := hF.self_of_nhds
  have x0 := right_ne_zero_of_mul ht.1
  have DL := (ln_defined_abs_real E t).2 x0
  have DA := abs_defined_real E t
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, hA⟩ := Section07_05_02.hasDerivAt_mul_exp_arcsech_add_log L (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E)
    (ExponentialOfInverseHyperbolicLaws.realWithHeads E) ((IsLogarithmOn.real_ln_abs E).deriv t x0) hF
  have e1 : 1 + -1 * env "a" * t = 1 + -(env "a" * t) := by ring
  simp only [one_mul, e1]
  refine ⟨_, fun _ => (env "a")⁻¹, _, fun v z => rfl, hA, hasDerivAt_const _ _, ?_, ?_, by ring⟩
  · exact ⟨mul_ne_zero k3 k4, k5, k1⟩
  · exact ⟨⟨ht, ⟨DA, DL⟩, k2⟩, k2⟩

theorem rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.conditions rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.body rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.result rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hp0 := hc
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.hasDerivAt_pow_comp (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.hasDerivAt_exp_arccosh_inv L.fn hc' ic R S ((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.exp_arccosh_inv h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  have hA := (hasDerivAt_id' t).fun_mul hE
  simp only [one_mul, e1]
  refine ⟨fun v => v * I.exp (I.fn .arccosh (env "a" * P.pow v (env "p"))⁻¹), fun _ => env "p" * (env "a")⁻¹,
    fun v => env "p" * (env "a")⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v y z => by ring, hA, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6]
    generalize I.exp (I.fn .arccosh (env "a" * P.pow t (env "p"))⁻¹) = Y at *
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.conditions rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.body rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.result rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  have hp0 := hc
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.hasDerivAt_pow_comp (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.hasDerivAt_exp_arccosh_inv L.fn hc' ic R S ((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.exp_arccosh_inv h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  obtain ⟨j1, j2⟩ := L.pow_succ_exponent hp
  have j3 := L.pow.ne_zero _ _ j1
  have j4 := L.alg.ne_zero _ _ j1
  have hW := (((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a" * env "p")).fun_inv (mul_ne_zero (mul_ne_zero a0 hp0) p0)).const_mul (-1)
  have m0 := mul_ne_zero (mul_ne_zero a0 hp0) p0
  simp only [one_mul, e1]
  refine ⟨fun v => -1 * (env "a" * env "p" * P.pow v (env "p"))⁻¹,
    fun v => (env "a")⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v z => by ring, hW,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6, j2, e0]
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.conditions rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.body rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.result rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.integrals := by
  refine L.two_integral_reduction_holds (by decide) fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  simp only [rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction] at hc hF ht ⊢
  read_rule at hc hF ht ⊢
  obtain ⟨m1, hp0⟩ := hc
  replace m1 : env "m" + 1 ≠ 0 := fun h => m1 (by linear_combination h)
  have near : ∀ v, P.powDefined v (env "p") → env "a" * P.pow v (env "p") ≠ 0 → ∃ u', u' ≠ 0 ∧
      HasDerivAt (fun v => env "a" * P.pow v (env "p")) u' v := fun v h1 h2 => by
    have v0 := L.pow.ne_zero _ _ h1
    refine ⟨_, ?_, (L.hasDerivAt_pow_comp (hasDerivAt_id' v) (.inr h1)).const_mul (env "a")⟩
    rw [L.pow_pred_exponent h1]
    exact mul_ne_zero (left_ne_zero_of_mul h2) (mul_ne_zero (mul_ne_zero hp0 (mul_ne_zero (right_ne_zero_of_mul h2) (inv_ne_zero v0))) one_ne_zero)
  have hp : P.powDefined t (env "p") := by tauto
  have t0 := L.pow.ne_zero _ _ hp
  have u0 : env "a" * P.pow t (env "p") ≠ 0 := by tauto
  have a0 := left_ne_zero_of_mul u0
  have p0 := right_ne_zero_of_mul u0
  have hf : I.fnDefined .arccosh (env "a" * P.pow t (env "p"))⁻¹ := by tauto
  obtain ⟨h, hE, hφ⟩ := X.hasDerivAt_exp_arccosh_inv L.fn hc' ic R S ((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr hp)).const_mul (env "a"))
    (hF.mono fun v hv => ⟨by tauto, by tauto, near v (by tauto) (by tauto)⟩)
  have e0 := X.exp_arccosh_inv h u0 hf
  have k1 := h.minus.1
  have k2 := h.plus.1
  have k3 := h.inv.1
  have k4 := h.plus.2
  have k6 := h.one
  have k7 := R.ne _ h.minus
  have k8 := R.ne _ h.plus
  have k9 := mul_ne_zero k8 k7
  have k10 := mul_ne_zero (mul_ne_zero p0 k8) k7
  have e1 : ∀ v, 1 + -1 * env "a" * P.pow v (env "p") = 1 + -(env "a" * P.pow v (env "p")) := fun v => by ring
  have hm : P.powDefined t (env "m") := by tauto
  obtain ⟨i1, i2⟩ := L.pow_succ_exponent hm
  obtain ⟨j1, j2⟩ := PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow L.pow L.alg 1 (-1) 0 (env "m" + -1 * env "p") hm hp (by push_cast; ring)
  simp only [zpow_one, zpow_neg, zpow_zero, mul_one] at j2
  have m2 := mul_ne_zero a0 m1
  have hA := ((L.hasDerivAt_pow_comp (hasDerivAt_id' t) (.inr i1)).fun_mul hE).mul_const (env "m" + 1)⁻¹
  simp only [one_mul, e1]
  refine ⟨fun v => P.pow v (env "m" + 1) * I.exp (I.fn .arccosh (env "a" * P.pow v (env "p"))⁻¹) * (env "m" + 1)⁻¹,
    fun _ => env "p" * (env "a" * (env "m" + 1))⁻¹,
    fun v => env "p" * (env "a" * (env "m" + 1))⁻¹ * (I.root (1 + env "a" * P.pow v (env "p")) 2 * I.root (1 + env "a" * P.pow v (env "p"))⁻¹ 2), _, fun v y z => by ring, hA, hasDerivAt_const _ _,
    (hφ.const_mul _).congr_deriv (mul_zero _), ?_, ?_, ?_, ?_⟩
  rotate_right
  · clear hF hE hφ near
    beta_reduce
    rw [L.pow_pred_exponent hp, k6, j2, show env "m" + 1 + -1 = env "m" by ring, i2]
    generalize I.exp (I.fn .arccosh (env "a" * P.pow t (env "p"))⁻¹) = Y at *
    generalize I.root (1 + -(env "a" * P.pow t (env "p"))) 2 = s at *
    generalize I.root (1 + env "a" * P.pow t (env "p")) 2 = r at *
    generalize P.pow t (env "p") = Z at *
    generalize P.pow t (env "m") = M at *
    field_simp
    try ring
  all_goals
    repeat' first | assumption | apply And.intro
    all_goals tauto

theorem rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.heads rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.heads], fun E _ => rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.heads rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction.heads], fun E _ => rubi07_05_02Rule020ExpOfArcsechOfXPowerReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.heads rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.heads], fun E _ => rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.heads rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction.heads], fun E _ => rubi07_05_02Rule024ExpOfArcsechOfXPowerOverXReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

theorem rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.heads rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.heads], fun E _ => rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E)⟩

theorem rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.heads rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction.heads], fun E _ => rubi07_05_02Rule025XPowerTimesExpOfArcsechOfXPowerReduction_holds_of_laws (.complexWithHeads E) (InverseFunctionDerivativeLaws.complex_with_heads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E)⟩

/-- `arccosh(1/(c + d x))` by parts; `c ≠ 0` is not needed. -/
theorem rubi07_05_02Rule001ArcsechOfLinearReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (hc' : ArccoshDerivativeLaws I) (R : ReciprocalRoots I) (S : SquareRootsOfConjugatesLaw I)
    (X : ExponentialOfInverseHyperbolicLaws I) (hz : ∀ (c d t : 𝕜), d ≠ 0 → (∀ᶠ v in 𝓝 t, c + d * v ≠ 0 ∧ I.fnDefined .arccosh (c + d * v)⁻¹) →
      -1 + (c + d * t)⁻¹ ≠ 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_05_02Rule001ArcsechOfLinearReduction.conditions rubi07_05_02Rule001ArcsechOfLinearReduction.body rubi07_05_02Rule001ArcsechOfLinearReduction.result rubi07_05_02Rule001ArcsechOfLinearReduction.integrals := by
  refine L.one_integral_reduction_holds fun env hc t hF => ?_
  simp only [rubi07_05_02Rule001ArcsechOfLinearReduction] at hc hF ⊢
  read_rule at hc hF ⊢
  have d0 : env "d" ≠ 0 := by tauto
  obtain ⟨u0, hf⟩ := hF.self_of_nhds
  have hu : HasDerivAt (fun v => env "c" + env "d" * v) (env "d") t := by simpa using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  obtain ⟨h, hW⟩ := hc'.arcsechRootLawsAt_and_hasDerivAt_arccosh_reciprocal R S hu u0 hf (hz _ _ _ d0 hF)
  obtain ⟨r1, r2⟩ := X.ratio _ h.minus h.plus
  have e1 : 1 + -1 * env "c" + -1 * env "d" * t = 1 + -(env "c" + env "d" * t) := by ring
  have e2 : 1 + env "c" + env "d" * t = 1 + (env "c" + env "d" * t) := by ring
  have m0 := h.minus.2
  have p0 := h.plus.2
  have r3 := r1.1
  have q0 := R.ne _ h.plus
  have q1 := R.ne _ h.minus
  have q2 := R.sq _ h.minus
  simp only [e1, e2]
  refine ⟨fun v => (env "c" + env "d" * v) * I.fn .arccosh (env "c" + env "d" * v)⁻¹ * (env "d")⁻¹, fun _ => 1, _, fun v z => by ring,
    (hu.fun_mul hW).mul_const (env "d")⁻¹, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  rotate_right
  · beta_reduce
    rw [r2]
    rw [← q2] at m0
    rw [show (1 + -(env "c" + env "d" * t))⁻¹ = (I.root (1 + -(env "c" + env "d" * t)) 2 ^ 2)⁻¹ by rw [q2]]
    generalize I.root (1 + -(env "c" + env "d" * t)) 2 = p at *
    generalize I.root (1 + (env "c" + env "d" * t)) 2 = q at *
    generalize I.fn .arccosh (env "c" + env "d" * t)⁻¹ = Y
    generalize env "c" + env "d" * t = w at *
    field_simp
    try ring
  all_goals tauto

theorem rubi07_05_02Rule001ArcsechOfLinearReduction_neg_one_add_inv_ne_zero_of_arccosh_defined (hc' : ArccoshDerivativeLaws I) (c d t : 𝕜) (d0 : d ≠ 0)
    (hN : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 ∧ I.fnDefined .arccosh (c + d * v)⁻¹) : -1 + (c + d * t)⁻¹ ≠ 0 := by
  have hu : HasDerivAt (fun v => c + d * v) d t := by simpa using ((hasDerivAt_id' t).const_mul d).const_add c
  have u0 := hN.self_of_nhds.1
  exact hc'.ne _ _ t (hN.mono fun v hv => hv.2) (hu.fun_inv u0) (div_ne_zero (neg_ne_zero.2 d0) (pow_ne_zero 2 u0))

theorem rubi07_05_02Rule001ArcsechOfLinearReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule001ArcsechOfLinearReduction.heads rubi07_05_02Rule001ArcsechOfLinearReduction .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule001ArcsechOfLinearReduction.heads], fun E _ => rubi07_05_02Rule001ArcsechOfLinearReduction_holds_of_laws (.realWithHeads E) (ArccoshDerivativeLaws.real_with_heads E) (.real E) (.real E) (ExponentialOfInverseHyperbolicLaws.realWithHeads E) (rubi07_05_02Rule001ArcsechOfLinearReduction_neg_one_add_inv_ne_zero_of_arccosh_defined (ArccoshDerivativeLaws.real_with_heads E))⟩

theorem rubi07_05_02Rule001ArcsechOfLinearReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_05_02Rule001ArcsechOfLinearReduction.heads rubi07_05_02Rule001ArcsechOfLinearReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_05_02Rule001ArcsechOfLinearReduction.heads], fun E _ => rubi07_05_02Rule001ArcsechOfLinearReduction_holds_of_laws (.complexWithHeads E) (ArccoshDerivativeLaws.complex_with_heads E) (.complex E) (.complex E) (ExponentialOfInverseHyperbolicLaws.complexWithHeads E) (rubi07_05_02Rule001ArcsechOfLinearReduction_neg_one_add_inv_ne_zero_of_arccosh_defined (ArccoshDerivativeLaws.complex_with_heads E))⟩

end OSR.Rubi

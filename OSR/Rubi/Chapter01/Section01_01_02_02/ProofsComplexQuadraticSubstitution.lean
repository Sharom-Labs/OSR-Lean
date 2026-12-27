module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules002To037
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LocallyConstantSubstitution

@[expose] public section
noncomputable section

/-! # Quadratic normalization on the complex principal branch -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ComplexQuadraticSubstitution

def quadratic : Expr := .app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
def normalized : Expr := .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "x") (.int 2)))
def half : Expr := .pow (.int 2) (.int (-1))
def recovered : Expr := .app2 .mul (.var "a") (.pow normalized (.int (-1)))

end ComplexQuadraticSubstitution

open ComplexQuadraticSubstitution

/-- Normalize by `y = x / √q`. Recover `x` as `y √(a / (1 - b y²))` before
raising it to `m`: splitting that power would change branches on some open sets. -/
def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch : CalculusRule :=
  { rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution with
    id := "integration.rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch"
    conditions := [.gt (.var "a") (.int 0)]
    offCutComplex := [quadratic]
    result := .app2 .mul (.pow (.var "a") (.app2 .add (.var "p") half)) (.var "I1")
    integrals := [("I1", .app2 .mul
      (.pow (.app2 .mul (.var "x") (.pow recovered half)) (.var "m"))
      (.pow (.pow normalized (.app2 .add (.app2 .add (.var "p") half) (.int 1))) (.int (-1))))]
    description := "Normalize the quadratic with the principal root and the unsplit x power" }

def rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.heads : List HeadSemantics := []

private theorem cpow_half_sq (q : ℂ) : (q ^ (2 : ℂ)⁻¹) ^ (2 : ℕ) = q := by
  rw [← Complex.cpow_mul_nat]
  norm_num

private theorem quadratic_deriv (a b t : ℂ) : HasDerivAt (fun v => a + b * v ^ 2) (b * (2 * t)) t := by
  simpa using (((hasDerivAt_pow 2 t).const_mul b).const_add a)

private theorem substitution_deriv {a b t : ℂ} (h : a + b * t ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => v * ((a + b * v ^ 2) ^ (2 : ℂ)⁻¹)⁻¹)
      (a * (((a + b * t ^ 2) ^ (2 : ℂ)⁻¹) ^ 3)⁻¹) t := by
  generalize hq : a + b * t ^ 2 = q at h ⊢
  have hq0 := Complex.slitPlane_ne_zero h
  let r := q ^ (2 : ℂ)⁻¹
  have hr : r ^ 2 = q := cpow_half_sq q
  have hr0 : r ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)
  have hD := quadratic_deriv a b t
  rw [← hq] at h
  have hD := hD.cpow_const (c := (2 : ℂ)⁻¹) h
  rw [hq, show (2 : ℂ)⁻¹ - 1 = -(2 : ℂ)⁻¹ by norm_num, Complex.cpow_neg] at hD
  refine ((hasDerivAt_id' t).fun_mul (hD.inv (by rwa [hq]))).congr_deriv ?_
  simp only [Pi.inv_apply, hq]
  change 1 * r⁻¹ + t * (-(2⁻¹ * r⁻¹ * (b * (2 * t))) / r ^ 2) = a * (r ^ 3)⁻¹
  field_simp
  linear_combination hr - hq

private theorem normalized_value {a b t q : ℂ} (h : a + b * t ^ 2 = q) (hq : q ≠ 0) :
    1 + -(b * (t * (q ^ (2 : ℂ)⁻¹)⁻¹) ^ 2) = a * q⁻¹ := by
  rw [mul_pow, inv_pow, cpow_half_sq]
  field_simp
  linear_combination h.symm

private theorem normalized_log {A : ℝ} {q : ℂ} (ha : 0 < A) (hq : q ∈ Complex.slitPlane) :
    (↑A * q⁻¹ : ℂ) ∈ Complex.slitPlane ∧ Complex.log (↑A * q⁻¹) = Complex.log A - Complex.log q := by
  have hq0 := Complex.slitPlane_ne_zero hq
  have harg := (Complex.mem_slitPlane_iff_arg.mp hq).1
  have hinv : q⁻¹.arg ≠ Real.pi := by
    rw [Complex.arg_inv, ite_eq_right harg]
    linarith [Complex.neg_pi_lt_arg q]
  have ha0 : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨Complex.mem_slitPlane_iff_arg.mpr ⟨by rwa [Complex.arg_real_mul _ ha], mul_ne_zero ha0 (inv_ne_zero hq0)⟩, ?_⟩
  rw [mul_comm (↑A : ℂ), Complex.log_mul_ofReal A ha _ (inv_ne_zero hq0), Complex.log_inv _ harg, sub_eq_add_neg, Complex.ofReal_log ha.le]

private theorem normalized_jacobian {A : ℝ} {q p : ℂ} (ha : 0 < A) (hq : q ∈ Complex.slitPlane) :
    (A : ℂ) ^ (p + 2⁻¹) * ((((A : ℂ) * q⁻¹) ^ (p + 2⁻¹ + 1))⁻¹ *
      ((A : ℂ) * ((q ^ (2 : ℂ)⁻¹) ^ 3)⁻¹)) = q ^ p := by
  have ha0 : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hq0 := Complex.slitPlane_ne_zero hq
  have hs := normalized_log ha hq
  nth_rw 3 [← Complex.exp_log ha0]
  rw [← Complex.cpow_mul_nat, ← Complex.cpow_neg, ← Complex.cpow_neg,
    Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 (inv_ne_zero hq0)),
    Complex.cpow_def_of_ne_zero hq0, Complex.cpow_def_of_ne_zero hq0, hs.2,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  ring


private theorem neg_one_domain (x : ℂ) (E : HeadInterpretation ℂ) :
    (PowerExtension.complexWithHeads E).powDefined x (-1) ↔ x ≠ 0 := by
  change x ∈ Complex.slitPlane ∨ x ≠ 0 ∧ (∃ k : ℤ, (-1 : ℂ) = k) ↔ x ≠ 0
  exact ⟨fun h => h.elim Complex.slitPlane_ne_zero And.left, fun h => Or.inr ⟨h, -1, by norm_num⟩⟩

private theorem complex_positive {a : ℂ} (h : a.im = 0 ∧ 0 < a.re) :
    ∃ A : ℝ, 0 < A ∧ a = A :=
  ⟨a.re, h.2, Complex.ext (by simp) (by simpa using h.1)⟩

private theorem quadratic_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.conditions rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.body [quadratic] := by
  intro env hc t hF
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation] at hc
  obtain ⟨A, ha, hA⟩ := complex_positive hc
  let q (v : ℂ) := env "a" + env "b" * v ^ 2
  have hq : ∃ᶠ s in 𝓝 t, q s ∈ Complex.slitPlane := by
    by_cases hz : t = 0 ∨ env "b" = 0
    · have hqt : q t ∈ Complex.slitPlane := by
        have h : (A : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ha)
        rcases hz with rfl | hb
        · simpa [q, hA] using h
        · simpa [q, hb, hA] using h
      exact ((quadratic_deriv (env "a") (env "b") t).continuousAt.eventually
        (Complex.isOpen_slitPlane.mem_nhds hqt)).frequently
    · push Not at hz
      exact frequently_mem_slitPlane_of_hasDerivAt (quadratic_deriv _ _ t)
        (mul_ne_zero hz.2 (mul_ne_zero (by norm_num) hz.1))
  refine (hq.and_eventually hF.eventually_nhds).mono fun s ⟨hs, hsF⟩ => ?_
  have hqs := (quadratic_deriv (env "a") (env "b") s).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hsF, hqs] with v hv hvq
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  refine ⟨hv, ?_⟩
  simp only [List.mem_singleton, forall_eq]
  refine ⟨?_, ?_⟩
  · simp [quadratic, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue_complex_two]
  · simpa [quadratic, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, Complex.cpow_two, q] using (show q v ∈ Complex.slitPlane from hvq)

private theorem quadratic_substitution (E : HeadInterpretation ℂ) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.conditions
      (undefinedAtZerosOf (undefinedOnBranchCutsOf rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.body [quadratic]) [])
      rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.result rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.integrals rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.substs := by
  intro env hc t hF
  simp only [undefinedAtZerosOf, definedWithPowers_undefinedOnBranchCutsOf_complex] at hF
  simp only [undefinedAtZerosOf, evalWithPowers_undefinedOnBranchCutsOf]
  simp [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch, rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution,
    quadratic, normalized, half, recovered, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    neg_one_domain, PowerExtension.complexWithHeads, Complex.cpow_neg_one, Complex.cpow_two, Complex.cpow_one,
    intValue_complex_two, intValue_complex_neg_one, intValue_complex_one] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "m" = m, env "p" = p at *
  obtain ⟨A, ha, rfl⟩ := complex_positive hc
  let q := (A : ℂ) + b * t ^ 2
  let r := q ^ (2 : ℂ)⁻¹
  let y := t * r⁻¹
  let R (v : ℂ) := 1 + -(b * v ^ 2)
  let Q (v : ℂ) := (A : ℂ) * (R v)⁻¹
  have hqt : q ∈ Complex.slitPlane := hF.2.self_of_nhds
  have hq0 := Complex.slitPlane_ne_zero hqt
  have ha0 : (A : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hy : R y = (A : ℂ) * q⁻¹ := normalized_value rfl hq0
  have hRy : R y ∈ Complex.slitPlane := hy ▸ (normalized_log ha hqt).1
  have hQy : Q y = q := by
    dsimp [Q]
    rw [hy, mul_inv_rev, inv_inv]
    field_simp
  have hback : y * Q y ^ (2 : ℂ)⁻¹ = t := by
    rw [hQy]
    exact inv_mul_cancel_right₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hq0)) t
  have hR : ContinuousAt R y := by dsimp [R]; fun_prop
  have hQ : ContinuousAt Q y := continuousAt_const.mul (hR.inv₀ (Complex.slitPlane_ne_zero hRy))
  have hRn := hR.eventually (Complex.isOpen_slitPlane.mem_nhds hRy)
  have hQn := hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (hQy ▸ hqt))
  have hbackC : ContinuousAt (fun v => v * Q v ^ (2 : ℂ)⁻¹) y :=
    continuousAt_id.mul ((continuousAt_cpow_const (hQy ▸ hqt)).comp hQ)
  have hX := hbackC.eventually (hback.symm ▸ hF.1.1)
  have hAs : (A : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using ha)
  refine ⟨⟨⟨hF.2.mono (fun _ h => Or.inr (Or.inl h)),
    hF.2.mono (fun _ h => Or.inl (Complex.slitPlane_ne_zero h))⟩,
    ⟨⟨⟨hRn.mono (fun _ h => Or.inl (Complex.slitPlane_ne_zero h)),
      hQn.mono (fun _ h => Or.inr (Or.inl h))⟩, ?_⟩,
      hRn.mono (fun _ h => Or.inl h), hRn.mono (fun _ h => Or.inl fun hz =>
        False.elim (Complex.slitPlane_ne_zero h hz))⟩⟩, fun Φ hΦ => ⟨Or.inl hAs, ?_⟩⟩
  · filter_upwards [hX, hRn] with v hv hRv
    rcases hv with hs | ⟨hn, k, hk⟩
    · exact Or.inl hs
    · exact Or.inr ⟨⟨fun h => hn (by rw [h, zero_mul]), ha0, Complex.slitPlane_ne_zero hRv⟩, k, hk⟩
  · have hD := ((hΦ.comp t (substitution_deriv hqt)).const_mul ((A : ℂ) ^ (p + 2⁻¹)))
    refine hD.congr_deriv ?_
    change (A : ℂ) ^ (p + 2⁻¹) * (((y * Q y ^ (2 : ℂ)⁻¹) ^ m * (R y ^ (p + 2⁻¹ + 1))⁻¹) *
      ((A : ℂ) * (r ^ 3)⁻¹)) = t ^ m * q ^ p
    rw [hback, hy]
    simpa only [mul_assoc, mul_left_comm] using congrArg (fun v => t ^ m * v) (normalized_jacobian (p := p) ha hqt)

theorem rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch_holds_complex :
    rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.HoldsForAllExponentsWithHeads
      rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.heads .complex := .of_off_all_cuts (by decide) <| by
  exact holdsOffAllCutsWithHeads_substitution_off_cuts_without_excluded
    ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning,
      rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch.heads])
    quadratic_thin quadratic_substitution

private theorem principal_branch_instance :
    let E := HeadInterpretation.none (α := ℂ)
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "x" then 1 + Complex.I else if s = "m" ∨ s = "p" then 1 / 2 else 1
    let r := rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  dsimp only
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  norm_num [rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitutionPrincipalBranch,
    rubi01_01_02_02Rule028XPowerTimesQuadraticBinomialPowerSubstitution, quadratic,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, intValue_complex_two,
    Complex.cpow_two, pow_two, Complex.mem_slitPlane_iff, Complex.mul_im, Complex.mul_re]

end OSR.Rubi

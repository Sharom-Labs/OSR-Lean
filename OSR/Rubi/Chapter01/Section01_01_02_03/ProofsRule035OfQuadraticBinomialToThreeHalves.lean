module

import OSR.SymbolicDerivative.ComplexLaws
import OSR.Toolkit.HalfPowerLaws
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules008To052
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_02_03.ProofsRules008To049InClosedForm -- shake: keep (proof discovery)
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.EllipticArctan
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.RootQuotient

@[expose] public section
noncomputable section

/-! # The two independent cuts of the quadratic-binomial elliptic E rule -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The radicand of the single arctangent. -/
def quadraticThreeHalvesArctanCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "c") (.int (-1))))
    (.pow (.var "x") (.int 2)))

/-- The common radicand of the elliptic kernel and the printed denominator. -/
def quadraticThreeHalvesEllipticCut : Expr :=
  .app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))))
    (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))

/-- Keep the printed formula exactly where its arctangent and elliptic denominator are defined. -/
def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm with
    id := rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quadraticThreeHalvesEllipticCut, quadraticThreeHalvesArctanCut] }

def rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.heads

private theorem quadratic_three_halves_body (E : HeadInterpretation ℂ) {env : String → ℂ} {t : ℂ}
    (ha : env "a" ≠ 0) (hb : env "b" ≠ 0) (hc : env "c" ≠ 0) (hd : env "d" ≠ 0)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.x v) rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.body) :
    ∀ᶠ v in 𝓝 t, env "a" + env "b" * v ^ 2 ∈ Complex.slitPlane ∧
      env "c" + env "d" * v ^ 2 ∈ Complex.slitPlane := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, intValue?_two_complex, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_eq_some_iff] at hF
  exact (eventually_quadratic_mem_slitPlane ha hb hF.1).and
    (eventually_quadratic_mem_slitPlane hc hd (hF.2.1.2.mono fun v hv =>
      (L.pow_three_halves_eq_mul_root hv).1.2))

private theorem quadratic_three_halves_cuts_thin (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.x rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.conditions rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.body rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts.offCutComplex := by
  have K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane ?_
  intro env hc t hF e he
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one] at hc
  obtain ⟨-, -, ha, hb, hc, hd⟩ := hc
  have hS := quadratic_three_halves_body E ha hb hc hd hF
  have hB := hS.mono fun _ hx => Complex.slitPlane_ne_zero hx.2
  change e ∈ [quadraticThreeHalvesEllipticCut, quadraticThreeHalvesArctanCut] at he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · refine ⟨hB.mono fun v hv => ?_, quadratic_ratio_varies_or_mem_slitPlane (q := env "b") hc ha hB fun v => ?_⟩
    · simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesEllipticCut, DefinedWithPowers, evalWithPowers, K.pow_two, ha, hv]
    · simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesEllipticCut, evalWithPowers, K.pow_two, K.pow_neg_one]
  · refine ⟨Filter.Eventually.of_forall fun v => ?_, Or.inl
      (quadratic_hasNonzeroDerivativeNear (A := 1) (mul_ne_zero hd (inv_ne_zero hc)) fun v => ?_)⟩
    · simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesArctanCut, DefinedWithPowers, evalWithPowers, hc]
    · simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one]

/-- The original complex antiderivative on the exact domain of its expression. -/
theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts.heads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => quadratic_three_halves_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv : ∀ φ m, E.head ⟨"rubi1", "EllipticE"⟩ [φ, m] = Heads.complexEllipticE φ m := H.val
  have hd : ∀ φ m, E.headDefined ⟨"rubi1", "EllipticE"⟩ [φ, m] ↔ Heads.ComplexEllipticEDomain φ m := H.dom
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one] at hc
  obtain ⟨⟨-, hba⟩, ⟨-, hdc⟩, ha, hb, hc, hd0⟩ := hc
  have hS := quadratic_three_halves_body E ha hb hc hd0 hF
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesEllipticCut, quadraticThreeHalvesArctanCut,
    evalWithPowers, K.pow_neg_one, K.pow_two] at hC
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, hv, hd, K.pow_neg_one, K.pow_two, intValue?_eq_some_iff,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
  let q := ComplexFunctions.sqrt (d * c⁻¹)
  let A := fun x : ℂ => a + b * x ^ 2
  let B := fun x : ℂ => c + d * x ^ 2
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let V := fun x : ℂ => c * A x * ((B x)⁻¹ * a⁻¹)
  let m := 1 + -(b * c * (d⁻¹ * a⁻¹))
  have hq : q ^ 2 = d * c⁻¹ := SymbolicDerivative.FnC.sqrt_sq _
  have hq0 : q ≠ 0 := fun h => mul_ne_zero hd0 (inv_ne_zero hc) (by rw [← hq, h, zero_pow (by decide)])
  have hqd : d * c⁻¹ ∈ Complex.slitPlane := Or.inl hdc.2.2
  have hm : m ≠ 1 := by
    dsimp [m]
    intro h
    have he := add_left_cancel (h.trans (add_zero (1 : ℂ)).symm)
    exact (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hb hc) (mul_ne_zero (inv_ne_zero hd0) (inv_ne_zero ha)))) he
  have eB (x : ℂ) : B x = c * U x := by dsimp [B, U]; rw [mul_pow, hq]; field_simp
  have hUV : ∀ᶠ x in 𝓝 t, U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane := by
    simpa only [U, V, A, B, mul_pow, hq] using hC.2.and hC.1
  have hKey (x : ℂ) (hAB : A x ∈ Complex.slitPlane ∧ B x ∈ Complex.slitPlane)
      (hUV : U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane) := by
    have hB0 := Complex.slitPlane_ne_zero hAB.2
    have hU0 := Complex.slitPlane_ne_zero hUV.1
    have hBC : ContinuousAt B x := by dsimp [B]; fun_prop
    refine hasDerivAt_elliptic_single_arctan_with_prefactor (a := a) (c := c) (m := m) ha hc hm
      (show HasDerivAt (fun v => q * v) q x by simpa using (hasDerivAt_id' x).const_mul q)
      (by dsimp [A]; fun_prop) hBC (by dsimp [V, A]; fun_prop) hUV.1 hAB.1 hAB.2 hUV.2 ?_ ?_
    · have hU : 1 + (q * x) ^ 2 = B x / c := (eq_div_iff hc).2 (by rw [eB x]; dsimp only [U]; ring)
      rw [hU, mul_pow, hq]
      dsimp only [V, m, A]
      field_simp [ha, hc, hd0, hB0]
      dsimp only [B]; ring
    · filter_upwards [hBC.eventually_ne hB0] with v hv
      refine ⟨?_, eB v⟩
      dsimp [V]
      field_simp [hv, ha, hc]
  have hdom := (hS.and hUV).mono fun x hx => (hKey x hx.1 hx.2).1
  refine ⟨?_, ?_⟩
  · have hx2 : ∀ᶠ x : ℂ in 𝓝 t, (∃ n : ℤ, (2 : ℂ) = n ∧ (n < 0 → x ≠ 0)) ∨
        (PowerExtension.complexWithHeads E).powDefined x 2 :=
      Filter.Eventually.of_forall fun _ => Or.inl ⟨2, by norm_num, by omega⟩
    refine ⟨⟨⟨hx2, hS.mono fun _ h => Or.inl h.1⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact ⟨⟨⟨Or.inl ⟨-1, by norm_num, fun _ => hc⟩, Or.inl hqd⟩, hx2, hS.mono fun _ h => Or.inl h.2⟩,
        ⟨hx2, hS.mono fun _ h => Or.inl ⟨-1, by norm_num, fun _ => ⟨ha, Complex.slitPlane_ne_zero h.2⟩⟩⟩,
        hUV.mono fun _ h => Or.inl h.2⟩
    · exact (hS.and hUV).mono fun _ h => Or.inl ⟨-1, by norm_num, fun _ =>
        ⟨⟨⟨hc, hq0⟩, Heads.sqrt_ne_zero_of_mem_slitPlane h.1.2⟩, Heads.sqrt_ne_zero_of_mem_slitPlane h.2.2⟩⟩
    · exact ⟨⟨⟨Or.inl ⟨-1, by norm_num, fun _ => hc⟩, Or.inl hqd⟩, hUV.mono fun _ h => h.1⟩,
        Or.inl ⟨-1, by norm_num, fun _ => ⟨ha, hd0⟩⟩⟩
    · exact hdom.mono fun _ h => h.1
  · have hP := (L.pow_three_halves_eq_mul_root hF.2.1.2.2.self_of_nhds).2.2.1
    refine (((hKey t hS.self_of_nhds hUV.self_of_nhds).2.const_mul (c * q)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun v => ?_)).congr_deriv ?_
    · dsimp only [A, B, V, m, q]
      simp only [mul_inv]
      ring
    · rw [hP]
      change _ = ComplexFunctions.sqrt (A t) * (B t * ComplexFunctions.sqrt (B t))⁻¹
      field_simp [hc, hq0]

private theorem quadratic_slit_near {a b t : ℂ} (h : a + b * t ^ 2 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, a + b * x ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => a + b * x ^ 2) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts.conditions, c.Holds FieldInterpretation.complex env) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
        (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.body rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, Condition.Holds, Defined, eval,
      FieldInterpretation.complex, intValue?_neg_one_complex]
  · filter_upwards [quadratic_slit_near (a := 1) (b := 1) (t := 0) (by simp [Complex.mem_slitPlane_iff])] with x hx
    have hx : 1 + x ^ 2 ∈ Complex.slitPlane := by simpa only [one_mul] using hx
    have h0 := Complex.slitPlane_ne_zero hx
    norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, quadraticThreeHalvesArctanCut, quadraticThreeHalvesEllipticCut,
      undefinedOnBranchCutsOf, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex,
      intValue?_neg_one_complex, intValue?_two_complex, hx, h0, Complex.one_mem_slitPlane,
      Complex.cpow_ne_zero_iff, Complex.cpow_neg_one, Complex.cpow_ofNat]

/-- At `a = c = i`, `b = 2i`, `d = i/2`, `x = i`, the body is defined nearby but the
elliptic denominator is the square root of `-2`, outside its domain. -/
theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℂ := fun v => if v = "b" then 2 * Complex.I else if v = "d" then Complex.I / 2 else Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hb : 2 * Complex.I * Complex.I⁻¹ = 2 := by field_simp [Complex.I_ne_zero]
  have hd : Complex.I / 2 * Complex.I⁻¹ = 2⁻¹ := by field_simp [Complex.I_ne_zero]
  have hc : ∀ c ∈ rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, I, P, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hd, Complex.I_ne_zero]
  have eA : Complex.I + 2 * Complex.I * Complex.I ^ 2 = -Complex.I := by rw [Complex.I_sq]; ring
  have eB : Complex.I + Complex.I / 2 * Complex.I ^ 2 = Complex.I / 2 := by rw [Complex.I_sq]; ring
  have sA : Complex.I + 2 * Complex.I * Complex.I ^ 2 ∈ Complex.slitPlane := by
    rw [eA]; norm_num [Complex.mem_slitPlane_iff]
  have sB : Complex.I + Complex.I / 2 * Complex.I ^ 2 ∈ Complex.slitPlane := by
    rw [eB]; norm_num [Complex.mem_slitPlane_iff, Complex.div_im, Complex.normSq_apply]
  have hF : ∀ᶠ x in 𝓝 Complex.I, DefinedWithPowers I P (Function.update env "x" x) rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    filter_upwards [quadratic_slit_near sA, quadratic_slit_near sB] with x hA hB
    have h0 := Complex.slitPlane_ne_zero hB
    norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, I, P, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex,
      intValue?_two_complex, PowerExtension.complexWithHeads, hA, hB, Complex.cpow_ne_zero_iff, h0]
  have bad := (h.2 E hE env hc Complex.I hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, hb, hd, eA, eB, Complex.I_ne_zero] at bad
  have eA' : Complex.I + -(2 * Complex.I) = -Complex.I := by ring
  have eB' : Complex.I + -(Complex.I / 2) = Complex.I / 2 := by ring
  have hc0 : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have ratio : -(Complex.I * (-Complex.I) * ((Complex.I / 2)⁻¹ * Complex.I)) = -2 := by
    rw [← Complex.inv_I]
    field_simp [Complex.I_ne_zero]
  have hV := bad.1.2.1.2.2
  rw [eA', eB', ratio] at hV
  rcases hV with hV | hV | hV
  · norm_num [Complex.mem_slitPlane_iff] at hV
  · exact neg_ne_zero.mpr Complex.I_ne_zero hV
  · exact hc0 hV

theorem rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.heads rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℂ := fun v => if v = "b" then 2 * Complex.I else if v = "d" then Complex.I / 2 else Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hb : 2 * Complex.I * Complex.I⁻¹ = 2 := by field_simp [Complex.I_ne_zero]
  have hd : Complex.I / 2 * Complex.I⁻¹ = 2⁻¹ := by field_simp [Complex.I_ne_zero]
  have hc : ∀ c ∈ rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.conditions, ConditionHoldsWithPowers I P env c := by
    norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, I, P, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hb, hd, Complex.I_ne_zero]
  have eA : Complex.I + 2 * Complex.I * Complex.I ^ 2 = -Complex.I := by rw [Complex.I_sq]; ring
  have eB : Complex.I + Complex.I / 2 * Complex.I ^ 2 = Complex.I / 2 := by rw [Complex.I_sq]; ring
  have sA : Complex.I + 2 * Complex.I * Complex.I ^ 2 ∈ Complex.slitPlane := by
    rw [eA]; norm_num [Complex.mem_slitPlane_iff]
  have sB : Complex.I + Complex.I / 2 * Complex.I ^ 2 ∈ Complex.slitPlane := by
    rw [eB]; norm_num [Complex.mem_slitPlane_iff, Complex.div_im, Complex.normSq_apply]
  have hF : ∀ᶠ x in 𝓝 Complex.I, DefinedWithPowers I P (Function.update env "x" x) rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm.body := by
    filter_upwards [quadratic_slit_near sA, quadratic_slit_near sB] with x hA hB
    have h0 := Complex.slitPlane_ne_zero hB
    norm_num [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, I, P, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_neg_one_complex,
      intValue?_two_complex, PowerExtension.complexWithHeads, hA, hB, Complex.cpow_ne_zero_iff, h0]
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env]) hc Complex.I hF).1.self_of_nhds
  simp [rubi01_01_02_03Rule035SqrtQuadraticBinomialOverQuadraticBinomialToThreeHalvesClosedForm, env, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, hb, hd, eA, eB, Complex.I_ne_zero] at bad
  have eA' : Complex.I + -(2 * Complex.I) = -Complex.I := by ring
  have eB' : Complex.I + -(Complex.I / 2) = Complex.I / 2 := by ring
  have hc0 : Complex.I / 2 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  have ratio : -(Complex.I * (-Complex.I) * ((Complex.I / 2)⁻¹ * Complex.I)) = -2 := by
    rw [← Complex.inv_I]
    field_simp [Complex.I_ne_zero]
  have hV := bad.1.2.1.2.2
  rw [eA', eB', ratio] at hV
  rcases hV with hV | hV | hV
  · norm_num [Complex.mem_slitPlane_iff] at hV
  · exact neg_ne_zero.mpr Complex.I_ne_zero hV
  · exact hc0 hV

/-- At `a = c = d = i`, `b = 2i`, `x = 2i`, the body radicands are off their cuts,
and the elliptic radicand is positive, but the arctangent radicand is negative. -/
theorem quadratic_three_halves_arctan_cut_independent :
    let x : ℂ := 2 * Complex.I
    let A := Complex.I + 2 * Complex.I * x ^ 2
    let B := Complex.I + Complex.I * x ^ 2
    A ∈ Complex.slitPlane ∧ B ∈ Complex.slitPlane ∧
      (1 + x ^ 2 = -3) ∧ Complex.I * A / (Complex.I * B) = 7 / 3 := by
  dsimp only
  rw [show (2 * Complex.I) ^ 2 = -4 by rw [mul_pow, Complex.I_sq]; norm_num]
  rw [show Complex.I + 2 * Complex.I * (-4) = -7 * Complex.I by ring,
    show Complex.I + Complex.I * (-4) = -3 * Complex.I by ring]
  refine ⟨?_, ?_, by norm_num, ?_⟩
  · norm_num [Complex.mem_slitPlane_iff, Complex.mul_im]
  · norm_num [Complex.mem_slitPlane_iff, Complex.mul_im]
  · field_simp [Complex.I_ne_zero]

end OSR.Rubi

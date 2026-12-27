module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules023To026AndVersion4_16Rule022
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsRules023To024AndVersion4_16Rule022OfSqrtQuarticBinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticArctan
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # The two cuts of the double-arctangent amplitude for an inverse quartic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The arctangent radicand for the inverse quartic binomial. -/
def inverseQuarticArctanCut : Expr :=
  let q := Expr.pow (.app2 .mul (.var "b") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))
  .app2 .add (.int 1) (.app2 .mul (.pow q (.int 2)) (.pow (.var "x") (.int 2)))

/-- The common radicand of `EllipticF` and of the prefactor. -/
def inverseQuarticArctanEllipticCut : Expr :=
  .app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 4))))
    (.pow (.app2 .mul (.var "a") (.pow inverseQuarticArctanCut (.int 2))) (.int (-1)))

/-- Keep the printed antiderivative off the two independent cuts. -/
def rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm with
    id := rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [inverseQuarticArctanEllipticCut, inverseQuarticArctanCut] }

def rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

private theorem inverse_quartic_constants (E : HeadInterpretation ℂ) {a b : ℂ}
    (ha : a ≠ 0) (hb : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (b * a⁻¹)) :
    let q := (PowerExtension.complexWithHeads E).pow (b * a⁻¹) 4⁻¹
    (PowerExtension.complexWithHeads E).powDefined (b * a⁻¹) 4⁻¹ ∧ q ≠ 0 ∧ b = a * q ^ 4 := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let R := EllipticRadicandLaws.complex E
  have hi := R.pos _ hb
  have h := R.defined _ 4⁻¹ hi.1 hi.2
  obtain ⟨s, hs, -, -, -, hpow, he⟩ := R.exists_fourth_root_pow_eq_zpow (PowerAlgebraLaws.complex_with_heads E) hi.1 hi.2
  have hq : P.pow (b * a⁻¹) 4⁻¹ = s := by simpa using he 1
  dsimp only
  change _ ∧ P.pow (b * a⁻¹) 4⁻¹ ≠ 0 ∧ b = a * P.pow (b * a⁻¹) 4⁻¹ ^ 4
  refine ⟨h, hq ▸ hs, ?_⟩
  rw [hq, ← hpow, mul_left_comm, mul_inv_cancel₀ ha, mul_one]

private theorem inverse_quartic_normalize {a b q x : ℂ} (ha : a ≠ 0) (hb : b = a * q ^ 4)
    (hx : 1 + (q * x) ^ 2 ≠ 0) :
    (a + b * x ^ 4) * (a * (1 + (q * x) ^ 2) ^ 2)⁻¹ = 1 - (2 : ℂ)⁻¹ * (4 * (q * x) ^ 2 / (1 + (q * x) ^ 2) ^ 2) := by
  rw [hb]
  generalize hu : 1 + (q * x) ^ 2 = u at *
  field_simp [ha, hx]
  rw [← hu]
  ring

private theorem inverse_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  refine BranchCutsAreThin.cons (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_) (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_)
  · intro env hc t _ cut hcut
    obtain rfl := List.mem_singleton.1 hcut
    simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one] at hc
    obtain ⟨hd, hq, _⟩ := inverse_quartic_constants E hc.2.1 hc.1.2
    generalize hq' : (PowerExtension.complexWithHeads E).pow (env "b" * (env "a")⁻¹) 4⁻¹ = q at *
    refine ⟨.of_forall fun x => ?_, quadratic_hasNonzeroDerivativeNear (A := 1) (pow_ne_zero 2 hq) fun x => ?_⟩
    · simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, inverseQuarticArctanCut, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, hd, hc.2.1]
    · simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, inverseQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one, hq']
  · intro env hc t hF cut hcut
    obtain rfl := List.mem_singleton.1 hcut
    have hS := hF.mono fun x hx => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).2 inverseQuarticArctanCut (by simp)
    simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one] at hc
    obtain ⟨hd, hq, hb⟩ := inverse_quartic_constants E hc.2.1 hc.1.2
    simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, inverseQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one, ← mul_pow] at hS
    generalize hq' : (PowerExtension.complexWithHeads E).pow (env "b" * (env "a")⁻¹) 4⁻¹ = q at *
    have hU := hS.2.mono fun _ hx => Complex.slitPlane_ne_zero hx
    refine ⟨?_, ?_⟩
    · filter_upwards [hU] with x hx
      simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, inverseQuarticArctanEllipticCut, inverseQuarticArctanCut, DefinedWithPowers, evalWithPowers,
        K.pow_neg_one, K.pow_two, hd, hc.2.1, hq', ← mul_pow, hx]
    · obtain ⟨d, hD⟩ := double_arctan_radicand_hasNonzeroDerivativeNear (by norm_num : (2 : ℂ)⁻¹ ≠ 0) hq hU
      refine ⟨d, ?_⟩
      filter_upwards [hD, nhdsWithin_le_nhds hU] with x hx hx0
      refine ⟨hx.1.congr_of_eventuallyEq ?_, hx.2⟩
      have hcont : ContinuousAt (fun z : ℂ => 1 + (q * z) ^ 2) x := by fun_prop
      filter_upwards [hcont.eventually_ne hx0] with z hz
      simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, inverseQuarticArctanEllipticCut, inverseQuarticArctanCut, evalWithPowers,
        K.pow_neg_one, K.pow_two, complex_pow4, hq', ← mul_pow]
      simpa only [mul_inv, mul_comm (env "a")⁻¹] using inverse_quartic_normalize hc.2.1 hb hz

/-- On the remaining complex domain the arctangent chain and both principal roots are valid. -/
theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => inverse_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts,
    rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    K.pow_neg_one, K.pow_two, complex_pow4, ← mul_pow] at hc hF hC ⊢
  simp [inverseQuarticArctanEllipticCut, inverseQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one,
    complex_pow4, ← mul_pow] at hC
  generalize env "a" = a, env "b" = b at *
  obtain ⟨hqD, hq0, hb⟩ := inverse_quartic_constants E hc.2.1 hc.1.2
  generalize (PowerExtension.complexWithHeads E).pow (b * a⁻¹) 4⁻¹ = q at *
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let A := fun x : ℂ => a + b * x ^ 4
  let V := fun x : ℂ => A x * (a * U x ^ 2)⁻¹
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [V, U, A, mul_inv, mul_comm a⁻¹] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (hAx : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) := by
    have h0 := Complex.slitPlane_ne_zero hx.2
    have h1 : a * U x ^ 2 ≠ 0 := mul_ne_zero hc.2.1 (pow_ne_zero _ h0)
    have hcontA : ContinuousAt A x := by dsimp [A]; fun_prop
    have hcontD : ContinuousAt (fun v => a * U v ^ 2) x := by dsimp [U]; fun_prop
    have hcontV : ContinuousAt V x := hcontA.mul (hcontD.inv₀ h1)
    have fac : ∀ᶠ v in 𝓝 x, A v = a * U v ^ 2 * V v := by
      filter_upwards [hcontD.eventually_ne h1] with v hv
      dsimp only [V]
      rw [mul_left_comm, mul_inv_cancel₀ hv, mul_one]
    exact hasDerivAt_elliptic_double_arctan_with_prefactor (k := a) hc.2.1
      (by norm_num : (2 : ℂ)⁻¹ ≠ 1) ((hasDerivAt_id' x).const_mul q) hcontA hcontV
      hx.2 hAx hx.1 (inverse_quartic_normalize hc.2.1 hb h0) fac
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  constructor
  · have qd : (a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined a (-1)) ∧
        ((∃ n, (FieldInterpretation.complex.withHeadInterpretation E).toInt? 4⁻¹ = some n ∧
          (n < 0 → b ≠ 0 ∧ a ≠ 0)) ∨ (PowerExtension.complexWithHeads E).powDefined (b * a⁻¹) 4⁻¹) :=
      ⟨Or.inl hc.2.1, Or.inr hqD⟩
    have hn := hA.mono fun _ hv => Heads.sqrt_ne_zero_of_mem_slitPlane hv
    exact ⟨⟨⟨qd, ⟨qd, hS.mono fun _ hv => Or.inl ⟨hc.2.1, Complex.slitPlane_ne_zero hv.2⟩⟩,
      hS.mono fun x hv => ⟨intValue?_two_complex, Or.inl (by simpa only [V, U, A, mul_inv, mul_comm a⁻¹] using hv.1)⟩⟩,
      ⟨qd, hF.1⟩, hn.mono fun _ hv => Or.inl ⟨hq0, hv⟩⟩,
      ⟨qd, hS.mono fun _ hv => hv.2⟩, hdom⟩
  · have hD := ((key t hA.self_of_nhds hS.self_of_nhds).2.1).const_mul (2 * q)⁻¹
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) |>.congr_deriv ?_
    · dsimp only [A, V, U]
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, mul_inv, mul_comm a⁻¹]
      ring
    · change _ = (ComplexFunctions.sqrt (A t))⁻¹
      field_simp

private theorem inverse_quartic_sample_slit_near {t : ℂ} (ht : 1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, 1 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => 1 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds ht)

theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts env 0 := by
  refine ⟨fun _ => 1, ?_, ?_⟩
  · norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts,
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, Condition.Holds, Defined, eval,
      FieldInterpretation.complex, intValue?_neg_one_complex]
  · filter_upwards [inverse_quartic_sample_slit_near (t := 0) (by simp [Complex.mem_slitPlane_iff])] with x hx
    norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts,
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, Defined, eval,
      FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex,
      show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num), hx,
      Heads.sqrt_ne_zero_of_mem_slitPlane hx]

/-- With `a = b = 1` and `x = 2i`, the body radicand is 17 and the arctangent radicand is -3. -/
theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.heads
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℂ := fun _ => 1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers I P env c := by
    norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, I, P, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  have h4 : t ^ 4 = 16 := by dsimp [t]; rw [mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have ht : 1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x)
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [inverse_quartic_sample_slit_near ht] with x hx
    norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, I, P, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hq : P.pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  have bad := (h.2 E hE env hc t hF).1.self_of_nhds
  simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, complex_pow4,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 from hq,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

theorem rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm_not_holds_with_principal_values :
    ¬ CalculusRule.HoldsWithPrincipalValuesWithHeads rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.heads
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env : String → ℂ := fun _ => 1
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers I P env c := by
    norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, I, P, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]
  have h4 : t ^ 4 = 16 := by dsimp [t]; rw [mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have ht : 1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x)
      rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [inverse_quartic_sample_slit_near ht] with x hx
    norm_num [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, I, P, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hq : P.pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env]) hc t hF).1.self_of_nhds
  simp [rubi01_01_03_01Rule023OneOverSqrtQuarticBinomialClosedForm, env, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, complex_pow4,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 from hq,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

/-- Neither cut is implied by the other. Here `a = b = 1` and the arctangent is defined,
but the elliptic and prefactor radicand is negative. -/
theorem inverse_quartic_elliptic_cut_independent :
    let x : ℂ := (3 + 4 * Complex.I) / 5
    1 + x ^ 4 ∈ Complex.slitPlane ∧ 1 + x ^ 2 ∈ Complex.slitPlane ∧
      (1 + x ^ 4) / (1 + x ^ 2) ^ 2 = -(7 / 18) := by
  dsimp only
  have hu : 1 + (((3 + 4 * Complex.I) / 5 : ℂ)) ^ 2 = (18 + 24 * Complex.I) / 25 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      pow_succ, Complex.mul_re, Complex.mul_im]
  have hA : 1 + (((3 + 4 * Complex.I) / 5 : ℂ)) ^ 4 = (98 - 336 * Complex.I) / 625 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      pow_succ, Complex.mul_re, Complex.mul_im]
  rw [hu, hA]
  refine ⟨Or.inl ?_, Or.inl ?_, ?_⟩
  all_goals first | apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    pow_succ, Complex.mul_re, Complex.mul_im] | norm_num [Complex.div_re, Complex.normSq_apply]

end OSR.Rubi

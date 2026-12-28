module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_03.StatedRules034To106
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsBoundedWeightedInverseQuartic -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_03.ProofsRules045To106OfSqrtQuarticTrinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticArctan
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # The two cuts of the double-arctangent amplitude for a quadratic over the square root of a quartic -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The arctangent radicand for the weighted inverse quartic trinomial. -/
def weightedTrinomialQuarticArctanCut : Expr :=
  let q := Expr.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))
  .app2 .add (.int 1) (.app2 .mul (.pow q (.int 2)) (.pow (.var "x") (.int 2)))

/-- The common radicand of `EllipticE` and of the prefactor. -/
def weightedTrinomialQuarticArctanEllipticCut : Expr :=
  .app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
    (.pow (.app2 .mul (.var "a") (.pow weightedTrinomialQuarticArctanCut (.int 2))) (.int (-1)))

/-- Keep the printed antiderivative off the two independent cuts. -/
def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [weightedTrinomialQuarticArctanEllipticCut, weightedTrinomialQuarticArctanCut] }

def rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

private theorem weighted_trinomial_quartic_constants (E : HeadInterpretation ℂ) {a b : ℂ}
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

private theorem weighted_trinomial_quartic_parameter {a b c q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hc : c = a * q ^ 4) (hΔ : b ^ 2 + -(4 * a * c) ≠ 0) :
    let m := (2 : ℂ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))
    b = a * q ^ 2 * (2 - 4 * m) ∧ m ≠ 0 ∧ m ≠ 1 := by
  dsimp only
  have he : b = a * q ^ 2 * (2 - 4 * ((2 : ℂ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)))) := by
    rw [hc]; field_simp [ha, hq]; ring
  refine ⟨he, fun h => hΔ ?_, fun h => hΔ ?_⟩
  all_goals rw [h] at he; rw [he, hc]; ring

private theorem weighted_trinomial_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_double_arctan_quartic ?_
  intro env hc
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hc
  obtain ⟨hΔ, ⟨-, hca⟩, _, _, ha, _, _, _⟩ := hc
  obtain ⟨hd, hq, hcoef⟩ := weighted_trinomial_quartic_constants E ha hca
  generalize hq' : (PowerExtension.complexWithHeads E).pow (env "c" * (env "a")⁻¹) 4⁻¹ = q at *
  obtain ⟨hb, hm, -⟩ := weighted_trinomial_quartic_parameter ha hq hcoef hΔ
  refine ⟨q, _, hq, hm, ?_, ?_⟩
  · intro x
    simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialQuarticArctanCut,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, hd, ha, hq', ← mul_pow]
  · intro x hx
    constructor
    · simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialQuarticArctanEllipticCut,
        weightedTrinomialQuarticArctanCut, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hd, ha, hq', ← mul_pow, hx]
    · simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialQuarticArctanEllipticCut,
        weightedTrinomialQuarticArctanCut, evalWithPowers, K.pow_neg_one, K.pow_two, complex_pow4, hq', ← mul_pow]
      simpa only [div_eq_mul_inv, mul_inv, mul_comm (env "a")⁻¹] using double_arctan_quartic_radicand ha hb hcoef hx

/-- On the remaining complex domain the arctangent chain and both principal roots are valid. -/
theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads
      rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_trinomial_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts,
    rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    K.pow_neg_one, K.pow_two, complex_pow4, ← mul_pow] at hc hF hC ⊢
  simp [weightedTrinomialQuarticArctanEllipticCut, weightedTrinomialQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one,
    complex_pow4, ← mul_pow] at hC
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, ⟨-, hca⟩, hd0, he0, ha, hb0, hc0, _, hed⟩ := hc
  obtain ⟨hqD, hq0, hcoef⟩ := weighted_trinomial_quartic_constants E ha hca
  generalize (PowerExtension.complexWithHeads E).pow (c * a⁻¹) 4⁻¹ = q at *
  obtain ⟨hb, -, hm⟩ := weighted_trinomial_quartic_parameter ha hq0 hcoef hΔ
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let V := fun x : ℂ => A x * (a * U x ^ 2)⁻¹
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [V, U, A, mul_inv, mul_comm a⁻¹] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (hAx : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) := by
    exact hasDerivAt_elliptic_double_arctan_quartic ha hq0 hm hb hcoef hx.2 hAx
      (by simpa only [V, div_eq_mul_inv] using hx.1)
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  have qd : (a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined a (-1)) ∧
        ((∃ n, (FieldInterpretation.complex.withHeadInterpretation E).toInt? 4⁻¹ = some n ∧
          (n < 0 → c ≠ 0 ∧ a ≠ 0)) ∨ (PowerExtension.complexWithHeads E).powDefined (c * a⁻¹) 4⁻¹) :=
    ⟨Or.inl ha, Or.inr hqD⟩
  have hn := hA.mono fun _ hv => Heads.sqrt_ne_zero_of_mem_slitPlane hv
  have hu := hS.mono fun _ hv => Complex.slitPlane_ne_zero hv.2
  have he : e = -d * q ^ 2 := by linear_combination hed
  constructor
  · have hvd : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
        (A x * (((U x) ^ 2)⁻¹ * a⁻¹)) 2 :=
      hS.mono fun x hv => ⟨intValue?_two_complex, Or.inl
        (by simpa only [V, mul_inv, mul_comm a⁻¹] using hv.1)⟩
    exact ⟨⟨hF.1, qd, hu.mono fun _ hv => Or.inl ⟨ha, hv⟩⟩,
      ⟨⟨qd, ⟨qd, hu.mono fun _ hv => Or.inl ⟨ha, hv⟩⟩, hvd⟩, ⟨qd, hF.1⟩, hn.mono fun _ hv => Or.inl ⟨hq0, hv⟩⟩,
      ⟨⟨qd, hS.mono fun _ hv => hv.2⟩, ⟨qd, Or.inl hc0⟩⟩, hdom.mono fun _ hv => hv.1⟩
  · have hD := ((key t hA.self_of_nhds hS.self_of_nhds).2.2).const_mul d
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) |>.congr_deriv ?_
    · dsimp only [A, V, U]
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hv,
        div_eq_mul_inv, mul_inv, mul_comm a⁻¹]
      ring
    · simp only [A, he, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv]
      ring

/-- Rule 34 has the same integrand and primitive as rule 47 under stronger coefficient conditions. -/
def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [weightedTrinomialQuarticArctanEllipticCut, weightedTrinomialQuarticArctanCut] }

def rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads

private theorem weighted_trinomial_34_conditions_imply_47 (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) :
    ∀ c ∈ rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at h ⊢
  exact ⟨fun h0 => by have := h.1.2.2; rw [h0] at this; exact (lt_irrefl _ this),
    h.2.1, h.2.2.2⟩

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  have h := rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨h.1, fun E hE => ?_⟩
  have h := h.2 E hE
  exact ⟨fun env hc => h.1 env (weighted_trinomial_34_conditions_imply_47 E env hc),
    fun env hc => h.2 env (weighted_trinomial_34_conditions_imply_47 E env hc)⟩

private def weightedTrinomialArctanSample (s : String) : ℂ := if s = "b" then -3 else if s = "e" then -1 else 1

private theorem weighted_trinomial_arctan_sample_slit_near {t : ℂ} (h : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, 1 + -3 * x ^ 2 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => 1 + -3 * x ^ 2 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

private theorem weighted_trinomial_arctan_sample_refutes (r : CalculusRule)
    (hr : r.x = "x" ∧ r.body = rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body ∧ r.result = rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.result ∧ r.shape = .antideriv ∧
      r.excluded = [] ∧ r.offCutComplex = [])
    (hc : ∀ E : HeadInterpretation ℂ, ∀ c ∈ r.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) weightedTrinomialArctanSample c) :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads r .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have K := PowerDerivativeLaws.complexWithHeads E
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialArctanSample "x" x) rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [weighted_trinomial_arctan_sample_slit_near ht] with x hx
    simp only [neg_mul] at hx
    norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hG := h.2 E hE
  change r.HoldsOffBranchCutsWithPowers _ _ (BranchCutsAreThin _ _) r.offCutComplex at hG
  simp only [hr, CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers] at hG
  have bad := (hG weightedTrinomialArctanSample (hc E) t hF).1.self_of_nhds
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex,
    intValue?_two_complex, hq, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.2.1.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

/-- At `a = c = 1`, `b = -3`, `d = 1`, `e = -1`, and `x = 2i`, the integrand radicand is `29`,
but the arctangent radicand is `-3`, on its cut. -/
theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  refine weighted_trinomial_arctan_sample_refutes _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun E => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp,
    PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]

/-- At `a = c = 1`, `b = -3`, `d = 1`, `e = -1`, and `x = 2i`, the integrand radicand is `29`,
but the arctangent radicand is `-3`, on its cut. -/
theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  refine weighted_trinomial_arctan_sample_refutes _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun E => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp,
    PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]

private theorem weighted_trinomial_arctan_sample_refutes_principal (r : CalculusRule)
    (hr : r.x = "x" ∧ r.body = rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body ∧ r.result = rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.result ∧ r.shape = .antideriv ∧
      r.excluded = [] ∧ r.offCutComplex = [])
    (hK : ∀ E : HeadInterpretation ℂ, r.ConstantsAreOffCuts E weightedTrinomialArctanSample)
    (hc : ∀ E : HeadInterpretation ℂ, ∀ c ∈ r.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) weightedTrinomialArctanSample c) :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads r .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have K := PowerDerivativeLaws.complexWithHeads E
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialArctanSample "x" x) rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [weighted_trinomial_arctan_sample_slit_near ht] with x hx
    simp only [neg_mul] at hx
    norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hF' : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialArctanSample r.x x) r.body := by
    simpa only [hr.1, hr.2.1] using hF
  have bad := (h.antiderivative_at hr.2.2.2 hE weightedTrinomialArctanSample (hK E) (hc E) t hF').1.self_of_nhds
  rw [hr.1, hr.2.2.1] at bad
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  simp [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex,
    intValue?_two_complex, hq, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.2.1.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx


/-- The varying arctangent argument still meets its cut under principal values. -/
theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  refine weighted_trinomial_arctan_sample_refutes_principal _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ fun E => ?_
  · intro E
    constants_off_cuts [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, Complex.cpow_two]
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp,
      PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]


/-- The varying arctangent argument still meets its cut under principal values. -/
theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm .complex := by
  refine weighted_trinomial_arctan_sample_refutes_principal _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ fun E => ?_
  · intro E
    constants_off_cuts [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, Complex.cpow_two]
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp,
      PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]


private theorem weighted_trinomial_arctan_sample_applies (E : HeadInterpretation ℂ) :
    ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialArctanSample "x" x)
      (undefinedOnBranchCutsOf rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  have hqd : (PowerExtension.complexWithHeads E).powDefined (1 : ℂ) (4 : ℂ)⁻¹ :=
    Or.inl Complex.one_mem_slitPlane
  let U := fun x : ℂ => 1 + x ^ 2
  let V := fun x : ℂ => (1 + -(3 * x ^ 2) + x ^ 4) * ((U x) ^ 2)⁻¹
  have hU : ∀ᶠ x in 𝓝 0, U x ∈ Complex.slitPlane := by
    have hC : ContinuousAt U 0 := by dsimp [U]; fun_prop
    exact hC.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [U, Complex.one_mem_slitPlane]))
  have hV : ∀ᶠ x in 𝓝 0, V x ∈ Complex.slitPlane := by
    have hC : ContinuousAt V 0 := by dsimp [U, V]; fun_prop (disch := norm_num)
    exact hC.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [U, V, Complex.one_mem_slitPlane]))
  filter_upwards [weighted_trinomial_arctan_sample_slit_near (t := 0) (by simp [Complex.mem_slitPlane_iff]), hU, hV] with x hA hU' hV'
  simp only [neg_mul] at hA
  have hU0 := Complex.slitPlane_ne_zero hU'
  have hA0 := Heads.sqrt_ne_zero_of_mem_slitPlane hA
  norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, undefinedOnBranchCutsOf,
    weightedTrinomialQuarticArctanCut, weightedTrinomialQuarticArctanEllipticCut, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, complex_pow4,
    intValue?_neg_one_complex, intValue?_two_complex, hA, hA0, hq, hqd, U, V] at hU' hV' hU0 ⊢
  have half (z : ℂ) : (PowerExtension.complexWithHeads E).powDefined z (2 : ℂ)⁻¹ ↔ z ∈ Complex.slitPlane := by
    simpa only [one_div] using (complex_power_half_defined_iff_mem_slitPlane (E := E) z)
  simp [hq, hqd, half, hU', hV', hU0]

theorem rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨weightedTrinomialArctanSample, ?_, weighted_trinomial_arctan_sample_applies E⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule047QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by
      change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp, PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]

theorem rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm.body rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨weightedTrinomialArctanSample, ?_, weighted_trinomial_arctan_sample_applies E⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule034QuadraticBinomialOverSqrtQuarticTrinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by
      change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp, PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]

/-- The common radicand of `EllipticE` and of the prefactor. -/
def weightedBinomialQuarticArctanEllipticCut : Expr :=
  .app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
    (.pow (.app2 .mul (.var "a") (.pow weightedTrinomialQuarticArctanCut (.int 2))) (.int (-1)))

/-- Keep the printed antiderivative off the two independent cuts. -/
def rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm with
    id := rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [weightedBinomialQuarticArctanEllipticCut, weightedTrinomialQuarticArctanCut] }

def rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads

private theorem weighted_binomial_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_double_arctan_quartic ?_
  intro env hc
  simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hc
  obtain ⟨⟨-, hca⟩, _, _, ha, _, _⟩ := hc
  obtain ⟨hd, hq, hcoef⟩ := weighted_trinomial_quartic_constants E ha hca
  generalize hq' : (PowerExtension.complexWithHeads E).pow (env "c" * (env "a")⁻¹) 4⁻¹ = q at *
  refine ⟨q, 2⁻¹, hq, by norm_num, ?_, ?_⟩
  · intro x
    simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedTrinomialQuarticArctanCut,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, hd, ha, hq', ← mul_pow]
  · intro x hx
    constructor
    · simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedBinomialQuarticArctanEllipticCut,
        weightedTrinomialQuarticArctanCut, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hd, ha, hq', ← mul_pow, hx]
    · simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedBinomialQuarticArctanEllipticCut,
        weightedTrinomialQuarticArctanCut, evalWithPowers, K.pow_neg_one, K.pow_two, complex_pow4, hq', ← mul_pow]
      simpa only [zero_mul, add_zero, div_eq_mul_inv, mul_inv, mul_comm (env "a")⁻¹] using double_arctan_quartic_radicand ha (b := 0) (m := 2⁻¹) (by ring) hcoef hx

/-- On the remaining complex domain the arctangent chain and both principal roots are valid. -/
theorem rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.heads
      rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => weighted_binomial_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts,
    rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    K.pow_neg_one, K.pow_two, complex_pow4, ← mul_pow] at hc hF hC ⊢
  simp [weightedBinomialQuarticArctanEllipticCut, weightedTrinomialQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one,
    complex_pow4, ← mul_pow] at hC
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨⟨-, hca⟩, hd0, he0, ha, hc0, _, hed⟩ := hc
  obtain ⟨hqD, hq0, hcoef⟩ := weighted_trinomial_quartic_constants E ha hca
  generalize (PowerExtension.complexWithHeads E).pow (c * a⁻¹) 4⁻¹ = q at *
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let A := fun x : ℂ => a + c * x ^ 4
  let V := fun x : ℂ => A x * (a * U x ^ 2)⁻¹
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [V, U, A, mul_inv, mul_comm a⁻¹] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hF.2] with x hx hy
    exact (squareRootDefinedAndNonzero_complex_iff_mem_slitPlane (E := E)).1
      (.of_root_ne_zero R hx (K.ne_zero_of_ne_zero_or_powDefined_neg_one hy))
  have key (x : ℂ) (hAx : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) := by
    have hb : (0 : ℂ) = a * q ^ 2 * (2 - 4 * 2⁻¹) := by ring
    exact hasDerivAt_elliptic_double_arctan_quartic ha hq0 (by norm_num) hb hcoef hx.2
      (by simpa only [zero_mul, add_zero, A] using hAx)
      (by simpa only [zero_mul, add_zero, V, A, div_eq_mul_inv] using hx.1)
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  have qd : (a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined a (-1)) ∧
        ((∃ n, (FieldInterpretation.complex.withHeadInterpretation E).toInt? 4⁻¹ = some n ∧
          (n < 0 → c ≠ 0 ∧ a ≠ 0)) ∨ (PowerExtension.complexWithHeads E).powDefined (c * a⁻¹) 4⁻¹) :=
    ⟨Or.inl ha, Or.inr hqD⟩
  have hn := hA.mono fun _ hv => Heads.sqrt_ne_zero_of_mem_slitPlane hv
  have hu := hS.mono fun _ hv => Complex.slitPlane_ne_zero hv.2
  have he : e = -d * q ^ 2 := by linear_combination hed
  constructor
  · have hvd : ∀ᶠ x in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
        (A x * (((U x) ^ 2)⁻¹ * a⁻¹)) 2 :=
      hS.mono fun x hv => ⟨intValue?_two_complex, Or.inl
        (by simpa only [V, mul_inv, mul_comm a⁻¹] using hv.1)⟩
    exact ⟨⟨hF.1, qd, hu.mono fun _ hv => Or.inl ⟨ha, hv⟩⟩,
      ⟨⟨qd, ⟨qd, hu.mono fun _ hv => Or.inl ⟨ha, hv⟩⟩, hvd⟩, ⟨qd, hF.1⟩, hn.mono fun _ hv => Or.inl ⟨hq0, hv⟩⟩,
      ⟨qd, hS.mono fun _ hv => hv.2⟩, hdom.mono fun _ hv => hv.1⟩
  · have hD := ((key t hA.self_of_nhds hS.self_of_nhds).2.2).const_mul d
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) |>.congr_deriv ?_
    · dsimp only [A, V, U]
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hv,
        div_eq_mul_inv, mul_inv, mul_comm a⁻¹]
      ring
    · simp only [A, he, zero_mul, add_zero, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv]
      ring

private theorem weighted_binomial_arctan_sample_slit_near {t : ℂ} (h : 1 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, 1 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => 1 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

private theorem weighted_binomial_arctan_sample_applies (E : HeadInterpretation ℂ) :
    ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update weightedTrinomialArctanSample "x" x)
      (undefinedOnBranchCutsOf rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  have hqd : (PowerExtension.complexWithHeads E).powDefined (1 : ℂ) (4 : ℂ)⁻¹ :=
    Or.inl Complex.one_mem_slitPlane
  let U := fun x : ℂ => 1 + x ^ 2
  let V := fun x : ℂ => (1 + x ^ 4) * ((U x) ^ 2)⁻¹
  have hU : ∀ᶠ x in 𝓝 0, U x ∈ Complex.slitPlane := by
    have hC : ContinuousAt U 0 := by dsimp [U]; fun_prop
    exact hC.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [U, Complex.one_mem_slitPlane]))
  have hV : ∀ᶠ x in 𝓝 0, V x ∈ Complex.slitPlane := by
    have hC : ContinuousAt V 0 := by dsimp [U, V]; fun_prop (disch := norm_num)
    exact hC.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [U, V, Complex.one_mem_slitPlane]))
  filter_upwards [weighted_binomial_arctan_sample_slit_near (t := 0) (by simp [Complex.mem_slitPlane_iff]), hU, hV] with x hA hU' hV'
  have hU0 := Complex.slitPlane_ne_zero hU'
  have hA0 := Heads.sqrt_ne_zero_of_mem_slitPlane hA
  norm_num [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedTrinomialArctanSample, undefinedOnBranchCutsOf,
    weightedTrinomialQuarticArctanCut, weightedBinomialQuarticArctanEllipticCut, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, K.pow_two, K.pow_neg_one, complex_pow4,
    intValue?_neg_one_complex, intValue?_two_complex, hA, hA0, hq, hqd, U, V] at hU' hV' hU0 ⊢
  have half (z : ℂ) : (PowerExtension.complexWithHeads E).powDefined z (2 : ℂ)⁻¹ ↔ z ∈ Complex.slitPlane := by
    simpa only [one_div] using (complex_power_half_defined_iff_mem_slitPlane (E := E) z)
  simp [hq, hqd, half, hU', hV', hU0]

theorem rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨weightedTrinomialArctanSample, ?_, weighted_binomial_arctan_sample_applies E⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedFormAwayFromBranchCuts, rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, weightedTrinomialArctanSample, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by
      change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp, PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]

/-- With `a = c = d = 1`, `e = -1` and `x = 2i`, the body radicand is 17 and the arctangent radicand is -3. -/
theorem rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.heads
      rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let env := weightedTrinomialArctanSample
  let t : ℂ := 2 * Complex.I
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have K := PowerDerivativeLaws.complexWithHeads E
  have hc : ∀ c ∈ rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.conditions,
      ConditionHoldsWithPowers I P env c := by
    norm_num [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, env, weightedTrinomialArctanSample, I, P, ConditionHoldsWithPowers,
      DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 by change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1; simp,
      PowerExtension.complexWithHeads, Complex.one_mem_slitPlane]
  have h4 : t ^ 4 = 16 := by dsimp [t]; rw [mul_pow, show Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
  have ht : 1 + t ^ 4 ∈ Complex.slitPlane := by rw [h4]; exact Or.inl (by norm_num)
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update env "x" x)
      rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm.body := by
    filter_upwards [weighted_binomial_arctan_sample_slit_near ht] with x hx
    norm_num [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, env, weightedTrinomialArctanSample, I, P, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4,
      hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hq : P.pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE env (by constants_off_cuts [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, env, weightedTrinomialArctanSample]) hc t hF).1.self_of_nhds
  simp [rubi01_02_02_03Rule048QuadraticBinomialOverSqrtQuarticBinomialClosedForm, env, weightedTrinomialArctanSample, DefinedWithPowers,
    DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, complex_pow4,
    K.pow_neg_one, K.pow_two, intValue?_neg_one_complex, intValue?_two_complex, show (PowerExtension.complexWithHeads E).pow (1 : ℂ) 4⁻¹ = 1 from hq,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.2.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

/-- The arctangent radicand for the quartic over a squared quadratic. -/
def quadraticDenominatorQuarticArctanCut : Expr :=
  let q := Expr.app2 .root (.app2 .mul (.var "e") (.pow (.var "d") (.int (-1)))) (.int 2)
  .app2 .add (.int 1) (.app2 .mul (.pow q (.int 2)) (.pow (.var "x") (.int 2)))

/-- The common radicand of `EllipticE` and of the prefactor. -/
def quadraticDenominatorQuarticArctanEllipticCut : Expr :=
  .app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
    (.pow (.app2 .mul (.var "a") (.pow quadraticDenominatorQuarticArctanCut (.int 2))) (.int (-1)))

/-- Keep the printed antiderivative off the two independent cuts. -/
def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm with
    id := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quadraticDenominatorQuarticArctanEllipticCut, quadraticDenominatorQuarticArctanCut] }

def rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.heads

private theorem weighted_quartic_square_constants (E : HeadInterpretation ℂ) {a c d e : ℂ}
    (hd : d ≠ 0) (hp : (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (e * d⁻¹))
    (heq : c * d ^ 2 + -(a * e ^ 2) = 0) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let q := I.root (e * d⁻¹) 2
    I.rootDefined (e * d⁻¹) 2 ∧ q ≠ 0 ∧ e = d * q ^ 2 ∧ c = a * q ^ 4 := by
  let R := EllipticRadicandLaws.complex E
  obtain ⟨hr, hn⟩ := R.pos _ hp
  have hs := R.sq _ hr
  refine ⟨hr, R.root_ne_zero hr hn, ?_, ?_⟩
  · rw [hs]; field_simp
  · rw [show (FieldInterpretation.complex.withHeadInterpretation E).root (e * d⁻¹) 2 ^ 4 = (e * d⁻¹) ^ 2 by
        calc _ = ((FieldInterpretation.complex.withHeadInterpretation E).root (e * d⁻¹) 2 ^ 2) ^ 2 := by ring
                _ = _ := congrArg (fun z : ℂ => z ^ 2) hs]
    apply (mul_right_cancel₀ (pow_ne_zero 2 hd))
    calc
      c * d ^ 2 = a * e ^ 2 := by linear_combination heq
      _ = a * (e * d⁻¹) ^ 2 * d ^ 2 := by field_simp

/-- The normalized quartic times the inverse square of the quadratic weight. -/
private theorem hasDerivAt_elliptic_double_arctan_div_quadratic_sq {a b c d q m t : ℂ}
    (ha : a ≠ 0) (hd : d ≠ 0) (hq : q ≠ 0) (hm : m ≠ 1)
    (hb : b = a * q ^ 2 * (2 - 4 * m)) (hc : c = a * q ^ 4)
    (hU : 1 + (q * t) ^ 2 ∈ Complex.slitPlane) (hA : a + b * t ^ 2 + c * t ^ 4 ∈ Complex.slitPlane)
    (hV : (a + b * t ^ 2 + c * t ^ 4) / (a * (1 + (q * t) ^ 2) ^ 2) ∈ Complex.slitPlane) :
    let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
    let U := fun x : ℂ => 1 + (q * x) ^ 2
    let V := fun x : ℂ => A x / (a * U x ^ 2)
    Heads.ComplexEllipticEDomain (2 * ComplexFunctions.arctan (q * t)) m ∧
      HasDerivAt (fun x => (a / (2 * d ^ 2 * q)) * ((U x * ComplexFunctions.sqrt (V x) *
        (ComplexFunctions.sqrt (A x))⁻¹) * Heads.complexEllipticE (2 * ComplexFunctions.arctan (q * x)) m))
        (ComplexFunctions.sqrt (A t) / (d * U t) ^ 2) t := by
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let V := fun x : ℂ => A x / (a * U x ^ 2)
  have hu : U t ≠ 0 := Complex.slitPlane_ne_zero hU
  have huc : ContinuousAt U t := by dsimp [U]; fun_prop
  have hac : ContinuousAt A t := by dsimp [A]; fun_prop
  have hvc : ContinuousAt V t := hac.div (continuousAt_const.mul (huc.pow 2)) (mul_ne_zero ha (pow_ne_zero _ hu))
  have he : ∀ᶠ x in 𝓝 t, A x = a * U x ^ 2 * V x := by
    filter_upwards [huc.eventually_ne hu] with x hx
    dsimp only [V]
    field_simp [ha, hx]
  obtain ⟨hD, -, dE⟩ := hasDerivAt_elliptic_double_arctan_with_prefactor ha hm
    (show HasDerivAt (fun v => q * v) q t by simpa using (hasDerivAt_id' t).const_mul q)
    hac hvc hU hA hV (double_arctan_quartic_radicand ha hb hc hu) he
  refine ⟨hD.1, (dE.const_mul (a / (2 * d ^ 2 * q))).congr_deriv ?_⟩
  dsimp only [V]
  have hs := Heads.sqrt_ne_zero_of_mem_slitPlane hA
  field_simp [ha, hd, hq, hu, hs]
  have hs' : ComplexFunctions.sqrt (A t) ^ 2 = A t := Complex.cpow_ofNat_inv_pow (A t) 2
  rw [show a + b * t ^ 2 + t ^ 4 * c = A t by dsimp [A]; ring,
    show 1 + q ^ 2 * t ^ 2 = U t by simp [U, mul_pow], mul_div_cancel_left₀ _ (pow_ne_zero _ hu)]
  exact (div_eq_iff hs).2 (by rw [← pow_two, hs'])

private theorem quadratic_denominator_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  refine branchCutsAreThin_of_double_arctan_quartic ?_
  intro env hc
  simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at hc
  obtain ⟨hΔ, _, heq, ⟨-, hp⟩, ha, _, _, hd, _⟩ := hc
  obtain ⟨hr, hq, he, hcoef⟩ := weighted_quartic_square_constants E hd hp heq
  generalize hq' : (FieldInterpretation.complex.withHeadInterpretation E).root (env "e" * (env "d")⁻¹) 2 = q at *
  obtain ⟨hb, hm, -⟩ := weighted_trinomial_quartic_parameter ha hq hcoef hΔ
  refine ⟨q, _, hq, hm, ?_, ?_⟩
  · intro x
    simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorQuarticArctanCut,
      DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, hr, hd, ha, hq', ← mul_pow]
  · intro x hx
    constructor
    · simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorQuarticArctanEllipticCut,
        quadraticDenominatorQuarticArctanCut, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two, hr, hd, ha, hq', ← mul_pow, hx]
    · simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorQuarticArctanEllipticCut,
        quadraticDenominatorQuarticArctanCut, evalWithPowers, K.pow_neg_one, K.pow_two, complex_pow4, hq', ← mul_pow]
      simpa only [div_eq_mul_inv, mul_inv, mul_comm (env "a")⁻¹] using double_arctan_quartic_radicand ha hb hcoef hx

/-- The printed primitive uses the uncombined second-kind derivative on the two-cut domain. -/
theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.heads
      rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticE_allHeadsHaveMeaning_complex (fun E _ => quadratic_denominator_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticEHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts,
    rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    K.pow_neg_one, K.pow_two, complex_pow4, ← mul_pow] at hc hF hC ⊢
  simp [quadraticDenominatorQuarticArctanEllipticCut, quadraticDenominatorQuarticArctanCut,
    evalWithPowers, K.pow_two, K.pow_neg_one, complex_pow4, ← mul_pow] at hC
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
  obtain ⟨hΔ, _, heq, ⟨-, hp⟩, ha, _, hc0, hd0, he0⟩ := hc
  obtain ⟨hr, hq0, he, hcoef⟩ := weighted_quartic_square_constants E hd0 hp heq
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (e * d⁻¹) 2 = q at *
  obtain ⟨hb, -, hm⟩ := weighted_trinomial_quartic_parameter ha hq0 hcoef hΔ
  let U := fun x : ℂ => 1 + (q * x) ^ 2
  let A := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let V := fun x : ℂ => A x / (a * U x ^ 2)
  let m := (2 : ℂ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))
  have hS : ∀ᶠ x in 𝓝 t, V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane := by
    simpa only [V, U, A, div_eq_mul_inv, mul_inv, mul_comm a⁻¹] using hC.1.and hC.2
  have hA : ∀ᶠ x in 𝓝 t, A x ∈ Complex.slitPlane := by
    filter_upwards [hF.1, hS] with x hx hs
    obtain h | h := hx.2
    · exact h
    · exact False.elim (Complex.slitPlane_ne_zero hs.1 (by simp [V, A, h]))
  have key (x : ℂ) (hAx : A x ∈ Complex.slitPlane) (hx : V x ∈ Complex.slitPlane ∧ U x ∈ Complex.slitPlane) :=
    hasDerivAt_elliptic_double_arctan_div_quadratic_sq ha hd0 hq0 hm hb hcoef hx.2 hAx hx.1
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  have he2 : e ^ 2 = c * d ^ 2 * a⁻¹ := by
    rw [he, hcoef]; field_simp [ha]
  have hQ (x : ℂ) : d + e * x ^ 2 = d * U x := by rw [he]; dsimp [U]; ring
  have hV (x : ℂ) (hx : U x ∈ Complex.slitPlane) :
      e ^ 2 * A x * (c * (d + e * x ^ 2) ^ 2)⁻¹ = V x := by
    rw [he2, hQ]; dsimp [V]; field_simp [ha, hc0, hd0, Complex.slitPlane_ne_zero hx]
  have hm' : (2 * c * d + -(b * e)) * (d⁻¹ * (c⁻¹ * 4⁻¹)) = m := by
    dsimp [m]; rw [he]; field_simp [hd0, hc0]; ring
  constructor
  · have hQV (x : ℂ) (hx : U x ∈ Complex.slitPlane) :
        e ^ 2 * A x * (((d + e * x ^ 2) ^ 2)⁻¹ * c⁻¹) = V x := by
      simpa only [mul_inv, mul_comm c⁻¹] using hV x hx
    have hroot := hS.mono fun x hx => show (FieldInterpretation.complex.withHeadInterpretation E).rootDefined
        (e ^ 2 * A x * (((d + e * x ^ 2) ^ 2)⁻¹ * c⁻¹)) 2 from
      ⟨intValue?_two_complex, Or.inl (by rw [hQV x hx.2]; exact hx.1)⟩
    refine ⟨⟨⟨hS.mono (fun x hx => Or.inl ⟨hc0, by rw [hQ]; exact mul_ne_zero hd0 (Complex.slitPlane_ne_zero hx.2)⟩),
      hroot⟩, ⟨⟨Or.inl hd0, hr⟩, hF.1⟩, hA.mono (fun x hx => Or.inl ⟨⟨⟨hd0, he0⟩, hq0⟩, Heads.sqrt_ne_zero_of_mem_slitPlane hx⟩)⟩,
      ⟨⟨⟨Or.inl hd0, hr⟩, hS.mono fun _ hx => hx.2⟩, Or.inl ⟨hc0, hd0⟩⟩, ?_⟩
    rw [hm']
    exact hdom
  · refine ((key t hA.self_of_nhds hS.self_of_nhds).2.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [hS] with x hx
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hm']
      rw [show e ^ 2 * A x * (((d + e * x ^ 2) ^ 2)⁻¹ * c⁻¹) = V x by
        simpa only [mul_inv, mul_comm c⁻¹] using hV x hx.2, hQ]
      generalize ComplexFunctions.sqrt (V x) = z, ComplexFunctions.sqrt (A x) = w
      generalize Heads.complexEllipticE (2 * ComplexFunctions.arctan (q * x)) m = ell
      rw [he2]
      field_simp [ha, hc0, hd0, hq0]
      dsimp [U]
      ring
    · simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, hQ, A, U]

private def quadraticDenominatorArctanSample (s : String) : ℂ := if s = "b" then -3 else 1

private theorem quadratic_denominator_sample_arctan_slit_near {t : ℂ} (ht : 1 + t ^ 2 ≠ 0) :
    ∀ᶠ x in 𝓝 t, 1 + x ^ 2 ≠ 0 :=
  (show ContinuousAt (fun x : ℂ => 1 + x ^ 2) t by fun_prop).eventually_ne ht

private theorem quadratic_denominator_sample_body (E : HeadInterpretation ℂ) {t : ℂ}
    (ht : 1 + t ^ 2 ≠ 0) (hA : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update quadraticDenominatorArctanSample "x" x) rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.body := by
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [quadratic_denominator_sample_arctan_slit_near ht, weighted_trinomial_arctan_sample_slit_near hA] with x hx hAx
  simp only [neg_mul] at hAx
  norm_num [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorArctanSample, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, complex_pow4, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, intValue?_two_complex, hAx, hx]

private theorem quadratic_denominator_sample_conditions (E : HeadInterpretation ℂ) :
    ∀ c ∈ rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) quadraticDenominatorArctanSample c := by
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]

/-- With `a = c = d = e = 1`, `b = -3`, and `x = 2i`, the integrand radicand is `29` and
its denominator is nonzero, but the arctangent radicand is `-3`, on the cut. -/
theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.heads rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have hF := quadratic_denominator_sample_body E (t := t) (by rw [h2]; norm_num) ht
  have bad := (h.antiderivative_at ⟨rfl, rfl, rfl⟩ hE quadraticDenominatorArctanSample (by constants_off_cuts [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorArctanSample]) (quadratic_denominator_sample_conditions E) t hF).1.self_of_nhds
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ComplexFunctions.sqrt (1 : ℂ) = 1 := by simp [ComplexFunctions.sqrt]
  norm_num [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, K.pow_neg_one, K.pow_two, complex_pow4, hs,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, intValue?_two_complex] at bad
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

theorem rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ,
      (∀ c ∈ rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x : ℂ in 𝓝 0, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm.body rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨quadraticDenominatorArctanSample, quadratic_denominator_sample_conditions E, ?_⟩
  have hF := quadratic_denominator_sample_body E (t := 0) (by norm_num) (by simp [Complex.one_mem_slitPlane])
  have K := PowerDerivativeLaws.complexWithHeads E
  have hs : ComplexFunctions.sqrt (1 : ℂ) = 1 := by simp [ComplexFunctions.sqrt]
  let U := fun x : ℂ => 1 + x ^ 2
  let V := fun x : ℂ => (1 + -(3 * x ^ 2) + x ^ 4) * ((U x) ^ 2)⁻¹
  have hU : ∀ᶠ x in 𝓝 0, U x ∈ Complex.slitPlane :=
    (show ContinuousAt U 0 by dsimp [U]; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [U, Complex.one_mem_slitPlane]))
  have hV : ∀ᶠ x in 𝓝 0, V x ∈ Complex.slitPlane :=
    (show ContinuousAt V 0 by dsimp [U, V]; fun_prop (disch := norm_num)).eventually
      (Complex.isOpen_slitPlane.mem_nhds (by simp [U, V, Complex.one_mem_slitPlane]))
  filter_upwards [hF, hU, hV] with x hF' hU' hV'
  have hU0 := Complex.slitPlane_ne_zero hU'
  have half (z : ℂ) : (PowerExtension.complexWithHeads E).powDefined z (2 : ℂ)⁻¹ ↔ z ∈ Complex.slitPlane := by
    simpa only [one_div] using (complex_power_half_defined_iff_mem_slitPlane (E := E) z)
  norm_num [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedFormAwayFromBranchCuts, undefinedOnBranchCutsOf,
    quadraticDenominatorQuarticArctanCut, quadraticDenominatorQuarticArctanEllipticCut,
    DefinedWithPowers, evalWithPowers] at hF' ⊢
  norm_num [rubi01_02_02_03Rule096SqrtQuarticTrinomialOverQuadraticBinomialSquaredClosedForm, quadraticDenominatorArctanSample, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
    complex_pow4, hs, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_two_complex, intValue?_neg_one_complex, U, V] at hF' hU' hV' hU0 ⊢
  simp [half, hU', hU0, hV', hF', Complex.one_mem_slitPlane]

end OSR.Rubi

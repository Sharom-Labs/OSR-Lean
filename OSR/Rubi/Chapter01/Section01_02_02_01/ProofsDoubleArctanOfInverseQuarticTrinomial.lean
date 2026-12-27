module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_01.StatedRules014To041
public import OSR.Toolkit.RuleApplicability
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsBoundedInverseQuartic -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_02_01.ProofsRules014To041OfSqrtQuarticTrinomialInClosedForm -- shake: keep (proof discovery)
import OSR.Toolkit.EllipticArctan
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # The two cuts of the double-arctangent amplitude for an inverse quartic trinomial -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The arctangent radicand for the inverse quartic trinomial. -/
def trinomialQuarticArctanCut : Expr :=
  let q := Expr.pow (.app2 .mul (.var "c") (.pow (.var "a") (.int (-1)))) (.pow (.int 4) (.int (-1)))
  .app2 .add (.int 1) (.app2 .mul (.pow q (.int 2)) (.pow (.var "x") (.int 2)))

/-- The common radicand of `EllipticF` and of the prefactor. -/
def trinomialQuarticArctanEllipticCut : Expr :=
  .app2 .mul (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.int 4))))
    (.pow (.app2 .mul (.var "a") (.pow trinomialQuarticArctanCut (.int 2))) (.int (-1)))

/-- Keep the printed antiderivative off the two independent cuts. -/
def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [trinomialQuarticArctanEllipticCut, trinomialQuarticArctanCut] }

def rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem complex_pow4 (E : HeadInterpretation ℂ) (u : ℂ) :
    (PowerExtension.complexWithHeads E).pow u 4 = u ^ 4 := by
  have h := (PowerDerivativeLaws.complexWithHeads E).pow_int u 4
  push_cast at h
  exact h.trans (by norm_cast)

private theorem trinomial_quartic_constants (E : HeadInterpretation ℂ) {a b : ℂ}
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

private theorem trinomial_quartic_parameter {a b c q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0)
    (hc : c = a * q ^ 4) (hΔ : b ^ 2 + -(4 * a * c) ≠ 0) :
    let m := (2 : ℂ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹))
    b = a * q ^ 2 * (2 - 4 * m) ∧ m ≠ 0 ∧ m ≠ 1 := by
  dsimp only
  have he : b = a * q ^ 2 * (2 - 4 * ((2 : ℂ)⁻¹ + -(b * q ^ 2 * (c⁻¹ * 4⁻¹)))) := by
    rw [hc]; field_simp [ha, hq]; ring
  refine ⟨he, fun h => hΔ ?_, fun h => hΔ ?_⟩
  all_goals rw [h] at he; rw [he, hc]; ring

private theorem trinomial_quartic_cuts_thin (E : HeadInterpretation ℂ) :
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let r := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts
    BranchCutsAreThin I P r.x r.conditions r.body r.offCutComplex := by
  dsimp only [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts]
  have K := PowerDerivativeLaws.complexWithHeads E
  refine BranchCutsAreThin.cons (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_) (branchCutsAreThin_of_hasNonzeroDerivativeNear ?_)
  · intro env hc t _ cut hcut
    obtain rfl := List.mem_singleton.1 hcut
    simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two] at hc
    obtain ⟨hd, hq, _⟩ := trinomial_quartic_constants E hc.2.2.1 hc.2.1.2
    generalize hq' : (PowerExtension.complexWithHeads E).pow (env "c" * (env "a")⁻¹) 4⁻¹ = q at *
    refine ⟨.of_forall fun x => ?_, quadratic_hasNonzeroDerivativeNear (A := 1) (pow_ne_zero 2 hq) fun x => ?_⟩
    · simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialQuarticArctanCut, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one, hd, hc.2.2.1]
    · simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one, hq']
  · intro env hc t hF cut hcut
    obtain rfl := List.mem_singleton.1 hcut
    have hS := hF.mono fun x hx => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).2 trinomialQuarticArctanCut (by simp)
    simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two] at hc
    obtain ⟨hd, hq, hcoef⟩ := trinomial_quartic_constants E hc.2.2.1 hc.2.1.2
    simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one, ← mul_pow] at hS
    generalize hq' : (PowerExtension.complexWithHeads E).pow (env "c" * (env "a")⁻¹) 4⁻¹ = q at *
    obtain ⟨hb, hm, -⟩ := trinomial_quartic_parameter hc.2.2.1 hq hcoef (by simpa only [neg_mul] using hc.1)
    have hU := hS.2.mono fun _ hx => Complex.slitPlane_ne_zero hx
    refine ⟨?_, ?_⟩
    · filter_upwards [hU] with x hx
      simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialQuarticArctanEllipticCut, trinomialQuarticArctanCut, DefinedWithPowers, evalWithPowers,
        K.pow_neg_one, K.pow_two, hd, hc.2.2.1, hq', ← mul_pow, hx]
    · obtain ⟨d, hD⟩ := double_arctan_radicand_hasNonzeroDerivativeNear hm hq hU
      refine ⟨d, ?_⟩
      filter_upwards [hD, nhdsWithin_le_nhds hU] with x hx hx0
      refine ⟨hx.1.congr_of_eventuallyEq ?_, hx.2⟩
      have hcont : ContinuousAt (fun z : ℂ => 1 + (q * z) ^ 2) x := by fun_prop
      filter_upwards [hcont.eventually_ne hx0] with z hz
      simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialQuarticArctanEllipticCut, trinomialQuarticArctanCut, evalWithPowers,
        K.pow_neg_one, K.pow_two, complex_pow4, hq', ← mul_pow]
      simpa only [div_eq_mul_inv, mul_inv, mul_comm (env "a")⁻¹] using double_arctan_quartic_radicand hc.2.2.1 hb hcoef hz

/-- On the remaining complex domain the arctangent chain and both principal roots are valid. -/
theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads
      rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads
      rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by decide)
    ellipticF_allHeadsHaveMeaning_complex (fun E _ => trinomial_quartic_cuts_thin E) fun E hE env hc t hF hC => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have R := EllipticRadicandLaws.complex E
  have H := EllipticFHeadHasItsMeaning.complex hE
  have hv := H.val
  have hd := H.dom
  simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts,
    rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    K.pow_neg_one, K.pow_two, complex_pow4, ← mul_pow] at hc hF hC ⊢
  simp [trinomialQuarticArctanEllipticCut, trinomialQuarticArctanCut, evalWithPowers, K.pow_two, K.pow_neg_one,
    complex_pow4, ← mul_pow] at hC
  generalize env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨hqD, hq0, hcoef⟩ := trinomial_quartic_constants E hc.2.2.1 hc.2.1.2
  generalize (PowerExtension.complexWithHeads E).pow (c * a⁻¹) 4⁻¹ = q at *
  obtain ⟨hb, -, hm⟩ := trinomial_quartic_parameter hc.2.2.1 hq0 hcoef (by simpa only [neg_mul] using hc.1)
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
    exact hasDerivAt_elliptic_double_arctan_quartic hc.2.2.1 hq0 hm hb hcoef hx.2 hAx
      (by simpa only [V, div_eq_mul_inv] using hx.1)
  have hdom := (hA.and hS).mono fun x hx => (key x hx.1 hx.2).1
  constructor
  · have qd : (a ≠ 0 ∨ (PowerExtension.complexWithHeads E).powDefined a (-1)) ∧
        ((∃ n, (FieldInterpretation.complex.withHeadInterpretation E).toInt? 4⁻¹ = some n ∧
          (n < 0 → c ≠ 0 ∧ a ≠ 0)) ∨ (PowerExtension.complexWithHeads E).powDefined (c * a⁻¹) 4⁻¹) :=
      ⟨Or.inl hc.2.2.1, Or.inr hqD⟩
    have hn := hA.mono fun _ hv => Heads.sqrt_ne_zero_of_mem_slitPlane hv
    exact ⟨⟨⟨qd, ⟨qd, hS.mono fun _ hv => Or.inl ⟨hc.2.2.1, Complex.slitPlane_ne_zero hv.2⟩⟩,
      hS.mono fun x hv => ⟨intValue?_two_complex, Or.inl (by simpa only [V, U, A, mul_inv, mul_comm a⁻¹] using hv.1)⟩⟩,
      ⟨qd, hF.1⟩, hn.mono fun _ hv => Or.inl ⟨hq0, hv⟩⟩,
      ⟨⟨qd, hS.mono fun _ hv => hv.2⟩, ⟨qd, Or.inl hc.2.2.2.2⟩⟩, hdom⟩
  · have hD := (key t hA.self_of_nhds hS.self_of_nhds).2.1
    refine hD.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_) |>.congr_deriv ?_
    · dsimp only [A, V, U]
      simp only [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, div_eq_mul_inv, mul_inv, mul_comm a⁻¹]
      ring
    · simp only [one_div, one_mul, A]; rfl

/-- Rule 34 has the same integrand and primitive as rule 41 under stronger coefficient conditions. -/
def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm with
    id := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [trinomialQuarticArctanEllipticCut, trinomialQuarticArctanCut] }

def rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads : List HeadSemantics := rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads

private theorem trinomial_34_conditions_imply_41 (E : HeadInterpretation ℂ) (env : String → ℂ)
    (h : ∀ c ∈ rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) :
    ∀ c ∈ rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c := by
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, K.pow_neg_one, K.pow_two] at h ⊢
  exact ⟨fun h0 => by have := h.1.2.2; rw [h0] at this; exact (lt_irrefl _ this),
    h.2.1, h.2.2.2⟩

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.heads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts .complex := by
  have h := rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_holds_off_all_cuts
  refine ⟨h.1, fun E hE => ?_⟩
  have h := h.2 E hE
  exact ⟨fun env hc => h.1 env (trinomial_34_conditions_imply_41 E env hc),
    fun env hc => h.2 env (trinomial_34_conditions_imply_41 E env hc)⟩

private def trinomialArctanSample (s : String) : ℂ := if s = "b" then -3 else 1

private theorem trinomial_arctan_sample_slit_near {t : ℂ} (h : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 t, 1 + -3 * x ^ 2 + x ^ 4 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun x : ℂ => 1 + -3 * x ^ 2 + x ^ 4) t by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds h)

private theorem trinomial_arctan_sample_applies :
    ∀ᶠ x : ℂ in 𝓝 0, Defined FieldInterpretation.complex (Function.update trinomialArctanSample "x" x)
      rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts.body := by
  filter_upwards [trinomial_arctan_sample_slit_near (t := 0) (by simp [Complex.mem_slitPlane_iff])] with x hx
  simp only [neg_mul] at hx
  norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, Defined, eval, trinomialArctanSample, FieldInterpretation.complex,
    intValue?_neg_one_complex, intValue?_two_complex,
    show intValue? (4 : ℂ) = some 4 from (intValue?_eq_some_iff _ _).mpr (by norm_num), hx,
    Heads.sqrt_ne_zero_of_mem_slitPlane hx]

theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts env 0 := by
  refine ⟨trinomialArctanSample, ?_, trinomial_arctan_sample_applies⟩
  norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, Condition.Holds, Defined, eval, trinomialArctanSample,
    FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]

theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts_applies_complex :
    ∃ env, RuleAppliesAt FieldInterpretation.complex rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts env 0 := by
  refine ⟨trinomialArctanSample, ?_, trinomial_arctan_sample_applies⟩
  norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedFormAwayFromBranchCuts, rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, Condition.Holds, Defined, eval, trinomialArctanSample,
    FieldInterpretation.complex, intValue?_neg_one_complex, intValue?_two_complex]

private theorem trinomial_arctan_sample_refutes (r : CalculusRule)
    (hr : r.x = "x" ∧ r.body = rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.body ∧ r.result = rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.result ∧ r.shape = .antideriv ∧
      r.excluded = [] ∧ r.offCutComplex = [])
    (hc : ∀ E : HeadInterpretation ℂ, ∀ c ∈ r.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) trinomialArctanSample c) :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads r .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have K := PowerDerivativeLaws.complexWithHeads E
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update trinomialArctanSample "x" x) rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [trinomial_arctan_sample_slit_near ht] with x hx
    simp only [neg_mul] at hx
    norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hG := h.2 E hE
  change r.HoldsOffBranchCutsWithPowers _ _ (BranchCutsAreThin _ _) r.offCutComplex at hG
  simp only [hr, CalculusRule.HoldsOffBranchCutsWithPowers, CalculusRule.HoldsAwayFromExcludedPointsWithPowers,
    CalculusRule.HoldsForIntegrandWithPowers] at hG
  have bad := (hG trinomialArctanSample (hc E) t hF).1.self_of_nhds
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex,
    intValue?_two_complex, hq, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx

/-- At `a = c = 1`, `b = -3`, and `x = 2i`, the integrand radicand is `29`,
but the arctangent radicand is `-3`, on its cut. -/
theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm .complex := by
  refine trinomial_arctan_sample_refutes _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun E => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]

/-- At `a = c = 1`, `b = -3`, and `x = 2i`, the integrand radicand is `29`,
but the arctangent radicand is `-3`, on its cut. -/
theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm_not_holds_off_all_cuts :
    ¬ CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm .complex := by
  refine trinomial_arctan_sample_refutes _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ fun E => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]

private theorem trinomial_arctan_sample_refutes_principal (r : CalculusRule)
    (hr : r.x = "x" ∧ r.body = rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.body ∧ r.result = rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.result ∧ r.shape = .antideriv ∧
      r.excluded = [] ∧ r.offCutComplex = [])
    (hK : ∀ E : HeadInterpretation ℂ, r.ConstantsAreOffCuts E trinomialArctanSample)
    (hc : ∀ E : HeadInterpretation ℂ, ∀ c ∈ r.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) trinomialArctanSample c) :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads r .complex := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let t : ℂ := 2 * Complex.I
  have h2 : t ^ 2 = -4 := by dsimp [t]; rw [mul_pow, Complex.I_sq]; norm_num
  have h4 : t ^ 4 = 16 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, h2]; norm_num
  have ht : 1 + -3 * t ^ 2 + t ^ 4 ∈ Complex.slitPlane := by rw [h2, h4]; exact Or.inl (by norm_num)
  have K := PowerDerivativeLaws.complexWithHeads E
  have hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update trinomialArctanSample "x" x) rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.body := by
    filter_upwards [trinomial_arctan_sample_slit_near ht] with x hx
    simp only [neg_mul] at hx
    norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, DefinedWithPowers, evalWithPowers, K.pow_two, K.pow_neg_one,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      intValue?_neg_one_complex, intValue?_two_complex, complex_pow4, hx, Heads.sqrt_ne_zero_of_mem_slitPlane hx]
  have hF' : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update trinomialArctanSample r.x x) r.body := by
    simpa only [hr.1, hr.2.1] using hF
  have bad := (h.antiderivative_at hr.2.2.2 hE trinomialArctanSample (hK E) (hc E) t hF').1.self_of_nhds
  rw [hr.1, hr.2.2.1] at bad
  have hq : (PowerExtension.complexWithHeads E).pow (1 : ℂ) (4 : ℂ)⁻¹ = 1 := by
    change (1 : ℂ) ^ ((4 : ℂ)⁻¹ : ℂ) = 1
    simp
  simp [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers,
    evalArgumentsWithPowers, complex_pow4, K.pow_neg_one, K.pow_two, intValue?_neg_one_complex,
    intValue?_two_complex, hq, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation] at bad
  have hx : 1 + t ^ 2 ∈ Complex.slitPlane := bad.2.1.1.2
  rw [h2] at hx
  norm_num [Complex.mem_slitPlane_iff] at hx


/-- The varying arctangent argument still meets its cut under principal values. -/
theorem rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm .complex := by
  refine trinomial_arctan_sample_refutes_principal _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ fun E => ?_
  · intro E
    constants_off_cuts [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, Complex.cpow_two]
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [rubi01_02_02_01Rule034OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]


/-- The varying arctangent argument still meets its cut under principal values. -/
theorem rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm_not_holds_complex :
    ¬ CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm.heads rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm .complex := by
  refine trinomial_arctan_sample_refutes_principal _ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ fun E => ?_
  · intro E
    constants_off_cuts [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, Complex.cpow_two]
  · have K := PowerDerivativeLaws.complexWithHeads E
    norm_num [rubi01_02_02_01Rule041OneOverSqrtQuarticTrinomialClosedForm, trinomialArctanSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      K.pow_neg_one, K.pow_two, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]


/-- At the same coefficients, this point is off the arctangent cut but on the elliptic cut. -/
theorem trinomial_quartic_arctan_elliptic_cut_independent :
    let x : ℂ := (3 + 4 * Complex.I) / 5
    let A := 1 + -3 * x ^ 2 + x ^ 4
    let U := 1 + x ^ 2
    A ∈ Complex.slitPlane ∧ U ∈ Complex.slitPlane ∧ A / U ^ 2 = -(89 / 36) := by
  dsimp only
  have hU : 1 + (((3 + 4 * Complex.I) / 5 : ℂ)) ^ 2 = (18 + 24 * Complex.I) / 25 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      pow_succ, Complex.mul_re, Complex.mul_im]
  have hA : 1 + -3 * (((3 + 4 * Complex.I) / 5 : ℂ)) ^ 2 + (((3 + 4 * Complex.I) / 5 : ℂ)) ^ 4 =
      (623 - 2136 * Complex.I) / 625 := by
    apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
      pow_succ, Complex.mul_re, Complex.mul_im]
  rw [hU, hA]
  refine ⟨Or.inl ?_, Or.inl ?_, ?_⟩
  all_goals first | apply Complex.ext <;> norm_num [Complex.div_re, Complex.div_im, Complex.normSq_apply,
    pow_succ, Complex.mul_re, Complex.mul_im] | norm_num [Complex.div_re, Complex.normSq_apply]

end OSR.Rubi

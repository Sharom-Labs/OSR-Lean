module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialHypergeometric
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.Hypergeometric2F1Calc

@[expose] public section
noncomputable section

/-! # The complex chart for a pair of quadratic binomial powers

The printed normalization introduces the power of `1-z`. The nonterminating
chart requires this argument off the cut; the terminating chart needs no cut.
Both use the binomial-pair derivative with `X = x²`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def binomialCutSample (s : String) : ℂ :=
  if s = "a" then -1 else if s = "b" then 2 else if s = "p" then 1 / 2 else if s = "q" then -2 else 1

private theorem half_cut_sample_not_integer (j : ℤ) : (1 / 2 : ℂ) ≠ j := by
  intro h
  have he : (1 : ℂ) = (j : ℂ) * 2 := (div_eq_iff (by norm_num)).1 h
  have hj : (1 : ℤ) = j * 2 := by exact_mod_cast he
  omega

/-- At `a = -1`, `b = 2`, `c = d = 1`, `p = 1/2`, `q = -2` and `x = 1`,
the two binomial bases are positive but the newly introduced power has base `-1/2`. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm_not_holds_complex :
    ¬CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hc : ∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) binomialCutSample c := by
    norm_num [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, binomialCutSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation]
  have hA : ContinuousAt (fun x : ℂ => -1 + 2 * x ^ 2) 1 := by fun_prop
  have hC : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 := by fun_prop
  have nA := hA (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => -1 + 2 * x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
  have nC := hC (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => 1 + x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
  have hF : ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomialCutSample "x" x)
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.body := by
    filter_upwards [nA, nC] with x hx hy
    change -1 + 2 * x ^ 2 ∈ Complex.slitPlane at hx
    change 1 + x ^ 2 ∈ Complex.slitPlane at hy
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, binomialCutSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, hx, hy]
  have bad := (h.2 E hE binomialCutSample hc 1 hF).1.self_of_nhds
  norm_num [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, binomialCutSample,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.mem_slitPlane_iff, Complex.cpow_ofNat, Complex.cpow_neg_one, half_cut_sample_not_integer] at bad

def quadraticBinomialPairCut : Expr :=
  .app2 .mul (.app2 .mul (.var "c") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))))
    (.pow (.app2 .mul (.var "a") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))))) (.int (-1)))

/-- The normalized Rubi formula where `1-z` avoids the principal power cut. -/
def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts : CalculusRule :=
  { rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.id ++ "AwayFromBranchCuts"
    offCutComplex := [quadraticBinomialPairCut] }

def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.heads : List HeadSemantics :=
  rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads

theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.heads
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · apply branchCutsAreThin_of_hasNonzeroDerivativeNear
    intro env hcs t hF e he
    obtain rfl := List.mem_singleton.1 he
    have K := PowerDerivativeLaws.complexWithHeads E
    have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
    have hD := hcs _ (show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions[0] ∈ _ from List.mem_cons_self)
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, neg_mul] at hD
    have hC : ∀ᶠ v in 𝓝 t, env "c" + env "d" * v ^ 2 ≠ 0 := hF.mono fun v hv => by
      simp only [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, Function.update_self,
        ne_eq, String.reduceEq, not_false_eq_true, Function.update_of_ne, Int.cast_ofNat, K.pow_two, Expr.closed, Bool.false_eq_true, false_and, false_or] at hv
      exact K.ne_zero _ _ hv.2.2.2
    exact ⟨hC.mono fun v hv => by simp [show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.x = "x" from rfl, quadraticBinomialPairCut, DefinedWithPowers, evalWithPowers, K.pow_two, ha, hv],
      (HasNonzeroDerivativeNear.quadratic_ratio ha hc hD hC).congr fun v => by
        simp [show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.x = "x" from rfl, quadraticBinomialPairCut, evalWithPowers, K.pow_two, K.pow_neg_one]⟩
  · intro env hcs t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.heads, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads]) hE
    change ∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions, _ at hcs
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers _ _ (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.body [quadraticBinomialPairCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    have ha := ne_zero_of_conditionHoldsWithPowers hcs "a" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
    have hc := ne_zero_of_conditionHoldsWithPowers hcs "c" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
    have hq := hcs _ (show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hq
    generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, ep : env "p" = p, eq : env "q" = q at *
    let A := fun v : ℂ => a + b * v ^ 2
    let C := fun v : ℂ => c + d * v ^ 2
    let B := fun v => c * A v / (a * C v)
    let z := fun v => -(b * c - a * d) * v ^ 2 / (a * C v)
    have near : ∀ᶠ v in 𝓝 t,
        (PowerExtension.complexWithHeads E).powDefined (A v) p ∧
        (PowerExtension.complexWithHeads E).powDefined (C v) q ∧ B v ∈ Complex.slitPlane := by
      filter_upwards [hF] with v ⟨hbody, _, hcut⟩
      simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, evalWithPowers, K.pow_two, ea, eb, ec, ed, ep, eq] at hbody
      simp [quadraticBinomialPairCut, evalWithPowers, K.pow_two, K.pow_neg_one, ea, eb, ec, ed] at hcut
      exact ⟨hbody.1, hbody.2, by simpa [B, A, C, div_eq_mul_inv] using hcut⟩
    have hqb : q + 1 = -(2⁻¹ + p) := by linear_combination (1 / 2) * hq
    have hb : ¬IsNonpositiveInteger (2⁻¹ : ℂ) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by norm_num)
    have hZ (v : ℂ) (hC : C v ≠ 0) : 1 - z v = B v := one_sub_binomial_pair_argument ha hC
    have heZ (v : ℂ) : (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹) = z v := by
      simp only [z, C, div_eq_mul_inv, mul_inv_rev]; ring
    have h3 : (3 : ℂ) * 2⁻¹ = 2⁻¹ + 1 := by norm_num
    have hn : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (A v) p ∧
        (PowerExtension.complexWithHeads E).powDefined (C v) (2⁻¹ + p) ∧
        (PowerExtension.complexWithHeads E).powDefined (B v) p ∧ C v ≠ 0 ∧
        c * B v ^ p * C v ^ ((2 : ℂ)⁻¹ + p) ≠ 0 ∧
        Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) 2⁻¹ (-p) (2⁻¹ + 1) (z v) := by
      filter_upwards [near] with v ⟨hAv, hCv, hBv⟩
      have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
      refine ⟨hAv, ?_, Or.inl hBv, hC0, ?_, Or.inr ⟨rfl, hb, Or.inl (show 1 - z v ∈ Complex.slitPlane by rwa [hZ v hC0])⟩⟩
      · rw [show 2⁻¹ + p = -(q + 1) by linear_combination hqb]
        rcases K.defined_of_eq_add_int 1 hCv (show q + 1 = q + (1 : ℤ) by simp) with h | ⟨h, k, hk⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, -k, by rw [hk, Int.cast_neg]⟩
      · exact mul_ne_zero (mul_ne_zero hc (fun h => Complex.slitPlane_ne_zero hBv ((Complex.cpow_eq_zero_iff _ _).1 h).1))
          (fun h => hC0 ((Complex.cpow_eq_zero_iff _ _).1 h).1)
    have heB (v : ℂ) : c * (a + b * v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹) = B v := by
      simp [B, A, C, div_eq_mul_inv]
    refine ⟨?_, ?_⟩
    · filter_upwards [hn] with v ⟨hAv, hCv, hBv, hC0, hden, hhead⟩
      change c + d * v ^ 2 ≠ 0 at hC0
      have hAn : (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ 2) p := hAv
      have hCn : (PowerExtension.complexWithHeads E).powDefined (c + d * v ^ 2) (2⁻¹ + p) := hCv
      have hd1 : (PowerExtension.complexWithHeads E).pow (B v) p ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hden)
      have hd2 : (PowerExtension.complexWithHeads E).pow (c + d * v ^ 2) (2⁻¹ + p) ≠ 0 := right_ne_zero_of_mul hden
      simp [CalculusRule.awayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts,
        rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
        K.pow_two, K.pow_neg_one, H.dom, ea, eb, ec, ed, ep, eq, heZ, h3, heB, ha, hc, hAn, hCn, hBv, hC0, hden, hd1, hd2, hhead]
    · obtain ⟨hA0, hC0, hB0⟩ := near.self_of_nhds
      have hq' : (2 : ℂ) * (p + q + 1) + 1 = 0 := hq
      have dX : HasDerivAt (fun v : ℂ => v ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have main := hasDerivAt_binomial_pair_hypergeometric2F1 ha (by norm_num : (2 : ℂ) ≠ 0)
        hq' hb dX (by ring) hA0 hC0 hB0
      refine ((main.const_mul c⁻¹).congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp [CalculusRule.awayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, evalWithPowers, K.pow_two,
          evalWithPowers_undefinedOnBranchCutsOf, ea, eb, ec, ed, ep, eq, inv_mul_cancel_left₀ hc]
        rfl
      · filter_upwards [near] with v hv
        have hCv : C v ≠ 0 := K.ne_zero _ _ hv.2.1
        simp [CalculusRule.awayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts,
          rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, evalWithPowers, evalArgumentsWithPowers,
          K.pow_two, K.pow_neg_one, H.head, ea, eb, ec, ed, ep, eq, heZ, heB, h3]
        rw [show (a * d - b * c) * v ^ 2 / (a * (c + d * v ^ 2)) = z v by simp only [z, C]; ring]
        change v * A v ^ p * ((C v ^ (2⁻¹ + p))⁻¹ * ((B v ^ p)⁻¹ * c⁻¹)) *
          hypergeometric2F1 2⁻¹ (-p) (2⁻¹ + 1) (z v) =
          c⁻¹ * (v * A v ^ p * C v ^ (q + 1) * (1 - z v) ^ (-p) *
            hypergeometric2F1 2⁻¹ (-p) (2⁻¹ + 1) (z v))
        rw [hZ v hCv, hqb, Complex.cpow_neg, Complex.cpow_neg]
        ring

private def binomialOffCutSample (s : String) : ℂ := if s = "a" then 1 else binomialCutSample s

/-- At `a = c = d = 1`, `b = 2`, `p = 1/2`, `q = -2`, and `x = 0`,
the two binomial bases and the pulled-back head cut expression are all `1`. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.body
          rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts.offCutComplex) := by
  refine ⟨binomialOffCutSample, ?_, ?_⟩
  · norm_num [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm,
      binomialOffCutSample, binomialCutSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation]
  · have hA : ContinuousAt (fun x : ℂ => 1 + 2 * x ^ 2) 0 := by fun_prop
    have hC : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 0 := by fun_prop
    have hB : ContinuousAt (fun x : ℂ => (1 + 2 * x ^ 2) * (1 + x ^ 2)⁻¹) 0 :=
      hA.mul (hC.inv₀ (by norm_num))
    have h (f : ℂ → ℂ) (hf : ContinuousAt f 0) (h0 : f 0 = 1) : ∀ᶠ x in 𝓝 0, f x ∈ Complex.slitPlane :=
      hf (Complex.isOpen_slitPlane.mem_nhds (h0.symm ▸ Complex.one_mem_slitPlane))
    filter_upwards [h _ hA (by norm_num), h _ hC (by norm_num), h _ hB (by norm_num)] with x hx hy hz
    change 1 + 2 * x ^ 2 ∈ Complex.slitPlane at hx
    change 1 + x ^ 2 ∈ Complex.slitPlane at hy
    change (1 + 2 * x ^ 2) * (1 + x ^ 2)⁻¹ ∈ Complex.slitPlane at hz
    have hy0 := Complex.slitPlane_ne_zero hy
    change DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update binomialOffCutSample "x" x)
      (undefinedOnBranchCutsOf rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.body [quadraticBinomialPairCut])
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq]
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormAwayFromBranchCuts,
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, quadraticBinomialPairCut, binomialOffCutSample, binomialCutSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.cpow_neg_one, hx, hy, hy0, hz]

/-- The normalized chart also works on the cut when its hypergeometric series terminates. -/
def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating : CalculusRule :=
  { rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.id ++ "Terminating"
    conditions := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions ++
      [.int (.var "p"), .gt (.var "p") (.int 0)] }

def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating.heads : List HeadSemantics :=
  rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads

theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating.heads
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating.heads, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads]) hE
  have hcs' : ∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions, ConditionHoldsWithPowers
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c :=
    fun c h => hcs c (List.mem_append_left _ h)
  obtain ⟨-, k, hk⟩ := hcs (.int (.var "p")) (List.mem_append_right _ (by simp))
  have hp : env "p" = k := (intValue?_eq_some_iff _ _).1 hk
  have hkpos : 0 < k := by
    have hh := hcs (.gt (.var "p") (.int 0)) (List.mem_append_right _ (by simp))
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hp] using hh
  have ha := ne_zero_of_conditionHoldsWithPowers hcs' "a" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
  have hc := ne_zero_of_conditionHoldsWithPowers hcs' "c" (by simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm])
  have hq := hcs' _ (show rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions[1] ∈ _ from List.mem_cons_of_mem _ List.mem_cons_self)
  simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hp] at hq
  generalize ea : env "a" = a, eb : env "b" = b, ec : env "c" = c, ed : env "d" = d, eq : env "q" = q at *
  let A := fun v : ℂ => a + b * v ^ 2
  let C := fun v : ℂ => c + d * v ^ 2
  let B := fun v => c * A v / (a * C v)
  let z := fun v => -(b * c - a * d) * v ^ 2 / (a * C v)
  have near : ∀ᶠ v in 𝓝 t,
      (PowerExtension.complexWithHeads E).powDefined (A v) k ∧
      (PowerExtension.complexWithHeads E).powDefined (C v) q := by
    filter_upwards [hF] with v hv
    simpa [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm,
      DefinedWithPowers, evalWithPowers, K.pow_two, ea, eb, ec, ed, hp, eq, A, C] using hv
  have hqb : q + 1 = -(2⁻¹ + k) := by linear_combination (1 / 2) * hq
  have hb : ¬IsNonpositiveInteger (2⁻¹ : ℂ) := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (by norm_num)
  have heZ (v : ℂ) : (a * d + -(b * c)) * v ^ 2 * ((c + d * v ^ 2)⁻¹ * a⁻¹) = z v := by
    simp only [z, C, div_eq_mul_inv, mul_inv_rev]; ring
  have h3 : (3 : ℂ) * 2⁻¹ = 2⁻¹ + 1 := by norm_num
  have heB (v : ℂ) : c * (a + b * v ^ 2) * ((c + d * v ^ 2)⁻¹ * a⁻¹) = B v := by
    simp [B, A, C, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · filter_upwards [near] with v ⟨hAv, hCv⟩
    have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
    have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
    have hB0 : B v ≠ 0 := div_ne_zero (mul_ne_zero hc hA0) (mul_ne_zero ha hC0)
    have hBv : (PowerExtension.complexWithHeads E).powDefined (B v) k := K.int_defined _ _ hB0
    have hCn : (PowerExtension.complexWithHeads E).powDefined (c + d * v ^ 2) (2⁻¹ + k) := by
      rw [show 2⁻¹ + (k : ℂ) = -(q + 1) by linear_combination hqb]
      rcases K.defined_of_eq_add_int 1 hCv (show q + 1 = q + (1 : ℤ) by simp) with h | ⟨h, j, hj⟩
      · exact Or.inl h
      · exact Or.inr ⟨h, -j, by rw [hj, Int.cast_neg]⟩
    have hd1 : (PowerExtension.complexWithHeads E).pow (B v) k ≠ 0 := by
      change (B v) ^ (k : ℂ) ≠ 0
      rw [Complex.cpow_intCast]
      exact zpow_ne_zero _ hB0
    have hd2 : (PowerExtension.complexWithHeads E).pow (c + d * v ^ 2) (2⁻¹ + k) ≠ 0 := fun h =>
      hC0 ((Complex.cpow_eq_zero_iff _ _).1 h).1
    have hhead : Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) 2⁻¹ (-(k : ℂ)) (2⁻¹ + 1) (z v) :=
      Or.inr ⟨rfl, hb, Or.inr ⟨k.toNat, by exact_mod_cast congrArg Neg.neg (Int.toNat_of_nonneg hkpos.le).symm⟩⟩
    change c + d * v ^ 2 ≠ 0 at hC0
    have hAn : (PowerExtension.complexWithHeads E).powDefined (a + b * v ^ 2) k := hAv
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating,
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      K.pow_two, K.pow_neg_one, H.dom, ea, eb, ec, ed, hp, eq, heZ, h3, heB, ha, hc, hAn, hCn, hBv, hC0, hd1, hd2, hhead]
  · have dX : HasDerivAt (fun v : ℂ => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have main := hasDerivAt_binomial_pair_integral_hypergeometric2F1 (b := b) k ha hc (by norm_num : (2 : ℂ) ≠ 0)
      hq hb dX (by ring) near.self_of_nhds.2 (Or.inr hkpos.le)
    refine (main.congr_deriv ?_).congr_of_eventuallyEq ?_
    · simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm,
        evalWithPowers, K.pow_two, ea, eb, ec, ed, hp, eq]
      change _ = (a + b * t ^ 2) ^ (k : ℂ) * (c + d * t ^ 2) ^ q
      rw [Complex.cpow_intCast]
    · filter_upwards [near] with v ⟨hAv, hCv⟩
      have hA0 : A v ≠ 0 := K.ne_zero _ _ hAv
      have hC0 : C v ≠ 0 := K.ne_zero _ _ hCv
      simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm,
        evalWithPowers, evalArgumentsWithPowers, K.pow_two, K.pow_neg_one, H.head, ea, eb, ec, ed, hp, eq, heZ, heB, h3]
      rw [show (a * d - b * c) * v ^ 2 / (a * (c + d * v ^ 2)) = z v by simp only [z, C]; ring]
      change v * (A v ^ (k : ℂ)) * ((C v ^ (2⁻¹ + (k : ℂ)))⁻¹ * ((B v ^ (k : ℂ))⁻¹ * c⁻¹)) *
        hypergeometric2F1 2⁻¹ (-(k : ℂ)) (2⁻¹ + 1) (z v) =
        (a ^ k / c ^ (k + 1)) * (v * C v ^ (-(2 : ℂ)⁻¹) * hypergeometric2F1 2⁻¹ (-(k : ℂ)) (2⁻¹ + 1) (z v))
      rw [Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_add _ _ hC0, Complex.cpow_intCast,
        Complex.cpow_neg, zpow_add₀ hc, zpow_one]
      dsimp only [B]
      rw [div_zpow, mul_zpow, mul_zpow]
      have hpow : C v ^ ((2 : ℂ)⁻¹) ≠ 0 := fun h => hC0 ((Complex.cpow_eq_zero_iff _ _).1 h).1
      field_simp [zpow_ne_zero _ ha, zpow_ne_zero _ hc, zpow_ne_zero _ hA0, zpow_ne_zero _ hC0, hpow]

private def binomialTerminatingSample (s : String) : ℂ :=
  if s = "p" then 1 else if s = "q" then -(5 / 2) else binomialCutSample s

/-- With the counterexample's coefficients and point, `p = 1` and `q = -5/2`
give a terminating series even though `1-z = -1/2`. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating.body := by
  refine ⟨binomialTerminatingSample, ?_, ?_⟩
  · norm_num [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating,
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, binomialTerminatingSample, binomialCutSample,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
  · have hA : ContinuousAt (fun x : ℂ => -1 + 2 * x ^ 2) 1 := by fun_prop
    have hC : ContinuousAt (fun x : ℂ => 1 + x ^ 2) 1 := by fun_prop
    have nA := hA (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => -1 + 2 * x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
    have nC := hC (Complex.isOpen_slitPlane.mem_nhds (show (fun x : ℂ => 1 + x ^ 2) 1 ∈ Complex.slitPlane by norm_num))
    filter_upwards [nA, nC] with x hx hy
    change -1 + 2 * x ^ 2 ∈ Complex.slitPlane at hx
    change 1 + x ^ 2 ∈ Complex.slitPlane at hy
    simp [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormTerminating,
      rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, binomialTerminatingSample, binomialCutSample,
      DefinedWithPowers, evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, hx, hy]

end OSR.Rubi

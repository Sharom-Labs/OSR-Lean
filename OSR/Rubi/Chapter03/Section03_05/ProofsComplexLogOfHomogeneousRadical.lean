module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_05.ProofsLogOfDegenerateRadical
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.QuarticRootFactors
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SquareRootCalc

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem homogeneous_sqrt_defined_near_zero {E : HeadInterpretation ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ᶠ v in 𝓝 (0 : ℂ), (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (c * v ^ 2) 2) : False := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((-1 : ℂ) / c) (n := 2) (by decide)
  have ht : Tendsto (fun r : ℝ => s * (r : ℂ)) (𝓝[≠] 0) (𝓝 0) := by
    have hC : ContinuousAt (fun r : ℝ => s * (r : ℂ)) 0 :=
      continuousAt_const.mul Complex.continuous_ofReal.continuousAt
    simpa using hC.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ) (a := 0))
  have hh := ht.eventually h
  have hh' : ∀ᶠ r : ℝ in 𝓝[≠] 0, False := by
    filter_upwards [hh, self_mem_nhdsWithin] with r hr hr0
    have hr0 : r ≠ 0 := hr0
    have harg : c * (s * (r : ℂ)) ^ 2 = (-(r ^ 2) : ℝ) := by
      push_cast
      rw [mul_pow, hs]
      field_simp
    rw [harg, complex_root_two_defined_iff] at hr
    rcases hr with hr | hr
    · rw [Complex.mem_slitPlane_iff] at hr
      have hrpos : 0 < r ^ 2 := sq_pos_of_ne_zero hr0
      simp only [Complex.ofReal_re, Complex.ofReal_im, not_lt.mpr (neg_nonpos.mpr hrpos.le), ne_self_iff_false, or_self] at hr
    · simp [hr0] at hr
  exact hh'.exists.elim fun _ => id

private theorem homogeneous_sqrt_locally_linear {E : HeadInterpretation ℂ} {c t : ℂ}
    (h : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (c * v ^ 2) 2) :
    ∃ k : ℂ, k ^ 2 = c ∧ ∀ᶠ v in 𝓝 t,
      (FieldInterpretation.complex.withHeadInterpretation E).root (c * v ^ 2) 2 = k * v := by
  let I := FieldInterpretation.complex.withHeadInterpretation E
  change ∃ k : ℂ, k ^ 2 = c ∧ ∀ᶠ v in 𝓝 t, I.root (c * v ^ 2) 2 = k * v
  by_cases hc : c = 0
  · refine ⟨0, by simp [hc], .of_forall fun v => ?_⟩
    have h0 : I.root 0 2 = 0 := by
      change ComplexFunctions.sqrt 0 = 0
      simp [ComplexFunctions.sqrt]
    simp [hc, h0]
  have ht : t ≠ 0 := fun ht => homogeneous_sqrt_defined_near_zero hc (ht ▸ h)
  have hq0 := mul_ne_zero hc (pow_ne_zero 2 ht)
  let R := SquareRootLaws.complex E
  have dh : HasDerivAt (fun v => c * v ^ 2) (c * (2 * t ^ (2 - 1))) t := (hasDerivAt_pow 2 t).const_mul c
  have hroot := (R.deriv _ h.self_of_nhds hq0).comp t dh
  let k := I.root (c * t ^ 2) 2 / t
  have hk : ∀ᶠ v in 𝓝 t, (I.root (c * v ^ 2) 2 / v) ^ 2 = c := by
    filter_upwards [h, continuousAt_id.eventually_ne ht] with v hv hv0
    change v ≠ 0 at hv0
    rw [div_pow, R.sq _ hv, mul_div_cancel_right₀ _ (pow_ne_zero _ hv0)]
  have hC := hroot.continuousAt.div continuousAt_id ht
  refine ⟨k, hk.self_of_nhds, ?_⟩
  filter_upwards [eventually_const_of_sq hC hc hk, continuousAt_id.eventually_ne ht] with v hv hv0
  change v ≠ 0 at hv0
  exact (div_eq_iff hv0).mp hv

/-! # A conditional logarithm cut for a homogeneous square root

On a branch where the square root is `k x` with `k² = c`, the logarithm's
argument is `d + (e + f k)x`. If `e² = c f²`, its slope is either zero or
`2e`. The cut expression is `1` on the constant branch and the logarithm
argument on the moving branch. It therefore excludes no points from the
constant branch, even if `d` itself is on the principal cut.
-/

def homogeneousRadicalBalance : Condition :=
  .eq (.pow (.var "e") (.int 2)) (.app2 .mul (.var "c") (.pow (.var "f") (.int 2)))

def homogeneousRadicalLogCut : Expr :=
  .app2 .add (.int 1) (.app2 .mul
    (.app2 .div (.app2 .sub logRootArgument (.var "d"))
      (.app2 .mul (.app2 .mul (.int 2) (.var "e")) (.var "x")))
    (.app2 .sub logRootArgument (.int 1)))

private def homogeneousLogArg (E : HeadInterpretation ℂ) (c d e f x : ℂ) : ℂ :=
  d + e * x + f * (FieldInterpretation.complex.withHeadInterpretation E).root (c * x ^ 2) 2

private theorem homogeneous_log_arg_branches (E : HeadInterpretation ℂ) {c d e f t : ℂ}
    (hB : e ^ 2 = c * f ^ 2)
    (hR : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (c * v ^ 2) 2) :
    ∃ s : ℂ, (s = 0 ∨ s = 2 * e) ∧ ∀ᶠ v in 𝓝 t, homogeneousLogArg E c d e f v = d + s * v := by
  obtain ⟨k, hk, hEq⟩ := homogeneous_sqrt_locally_linear hR
  refine ⟨e + f * k, ?_, ?_⟩
  · have h : (e + f * k) * (e + f * k - 2 * e) = 0 := by
      calc
        _ = k ^ 2 * f ^ 2 - e ^ 2 := by ring
        _ = 0 := by rw [hk, hB, sub_self]
    exact (mul_eq_zero.mp h).imp_right sub_eq_zero.mp
  · filter_upwards [hEq] with v hv
    simp only [homogeneousLogArg, hv]
    ring

private theorem homogeneous_log_arg_has_deriv (E : HeadInterpretation ℂ) {c d e f t s : ℂ}
    (hEq : ∀ᶠ v in 𝓝 t, homogeneousLogArg E c d e f v = d + s * v)
    (hCut : s = 0 ∨ homogeneousLogArg E c d e f t ∈ Complex.slitPlane)
    {V : ℂ → ℂ} {v' k : ℂ} (hV : HasDerivAt V v' t) (hVal : V t = k * t) :
    HasDerivAt (fun x => V x * Complex.log (homogeneousLogArg E c d e f x))
      (v' * Complex.log (homogeneousLogArg E c d e f t) +
        k * (homogeneousLogArg E c d e f t - d) * (homogeneousLogArg E c d e f t)⁻¹) t := by
  have hL : HasDerivAt (fun x => Complex.log (homogeneousLogArg E c d e f x))
      ((homogeneousLogArg E c d e f t)⁻¹ * s) t := by
    rcases hCut with rfl | hS
    · rw [mul_zero]
      refine (hasDerivAt_const t (Complex.log d)).congr_of_eventuallyEq ?_
      exact hEq.mono fun x hx => by change Complex.log _ = Complex.log d; rw [hx, zero_mul, add_zero]
    · have hD : HasDerivAt (fun v => homogeneousLogArg E c d e f v) s t :=
        (by simpa using ((hasDerivAt_id' t).const_mul s |>.const_add d) : HasDerivAt (fun v => d + s * v) s t).congr_of_eventuallyEq hEq
      exact (Complex.hasDerivAt_log hS).comp t hD
  refine (hV.fun_mul hL).congr_deriv ?_
  rw [hVal]
  have hz : homogeneousLogArg E c d e f t - d = s * t := by rw [hEq.self_of_nhds]; ring
  rw [hz]
  ring

private def homogeneousLogSelector (d e w x : ℂ) : ℂ := 1 + ((w - d) / (2 * e * x)) * (w - 1)

private theorem homogeneous_log_selector (d e s x : ℂ) (he : e ≠ 0) (hx : x ≠ 0) (hs : s = 0 ∨ s = 2 * e) :
    homogeneousLogSelector d e (d + s * x) x = if s = 0 then 1 else d + s * x := by
  rcases hs with rfl | hs
  · simp [homogeneousLogSelector]
  · rw [hs, ite_eq_right (mul_ne_zero two_ne_zero he), homogeneousLogSelector]
    field_simp
    ring


private theorem homogeneous_guard_near (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (ha : env "a" = 0) (he : env "e" ≠ 0) (hB : env "e" ^ 2 = env "c" * env "f" ^ 2)
    (hR : ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "c" * v ^ 2) 2) :
    ∃ s : ℂ, (s = 0 ∨ s = 2 * env "e") ∧
      (∀ᶠ v in 𝓝 t, homogeneousLogArg E (env "c") (env "d") (env "e") (env "f") v = env "d" + s * v) ∧
      ∀ᶠ v in 𝓝 t,
        DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) homogeneousRadicalLogCut ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env "x" v) homogeneousRadicalLogCut = if s = 0 then 1 else env "d" + s * v := by
  have hc : env "c" ≠ 0 := fun hz => (pow_ne_zero 2 he) (by simp [hB, hz])
  have ht : t ≠ 0 := fun ht => homogeneous_sqrt_defined_near_zero hc (ht ▸ hR)
  obtain ⟨s, hs, hL⟩ := homogeneous_log_arg_branches E hB hR
  refine ⟨s, hs, hL, ?_⟩
  have K := PowerDerivativeLaws.complexWithHeads E
  filter_upwards [hR, hL, continuousAt_id.eventually_ne ht] with v hv hL hv0
  change v ≠ 0 at hv0
  refine ⟨?_, ?_⟩
  · simpa [homogeneousRadicalLogCut, logRootArgument, DefinedWithPowers, evalWithPowers,
      K.pow_two, ha, he, hv0, Expr.closed] using hv
  · simp only [homogeneousRadicalLogCut, logRootArgument, evalWithPowers, K.pow_two,
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
      Function.update_of_ne (by decide : "a" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "f" ≠ "x"), Function.update_self, Int.cast_ofNat, Int.cast_one, ha, zero_add]
    change homogeneousLogSelector (env "d") (env "e")
      (homogeneousLogArg E (env "c") (env "d") (env "e") (env "f") v) v = _
    rw [hL, homogeneous_log_selector _ _ _ _ he hv0 hs]

private theorem homogeneous_guard_thin (E : HeadInterpretation ℂ) (cs : List Condition) (body : Expr)
    (hcs : ∀ env : String → ℂ, (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) env c) →
      env "a" = 0 ∧ env "e" ≠ 0 ∧ env "e" ^ 2 = env "c" * env "f" ^ 2)
    (hbody : ∀ (env : String → ℂ) (v : ℂ), env "a" = 0 →
      DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env "x" v) body →
      (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "c" * v ^ 2) 2) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" cs body [homogeneousRadicalLogCut] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t hF arg hArg => ?_
  obtain rfl := List.mem_singleton.1 hArg
  obtain ⟨ha, he, hb⟩ := hcs env hc
  obtain ⟨s, hs, _, hd⟩ := homogeneous_guard_near E env t ha he hb (hF.mono fun v hv => hbody env v ha hv)
  refine ⟨hd.mono fun _ h => h.1, ?_⟩
  by_cases hz : s = 0
  · exact Or.inr (hd.mono fun _ h => by simp [h.2, hz])
  · exact Or.inl ((((HasNonzeroDerivativeNear.var t).const_mul hz).const_add (env "d")).congr_near
      (hd.mono fun _ h => by simpa [hz] using h.2))

private theorem homogeneous_guard_log_branch (E : HeadInterpretation ℂ) (env : String → ℂ) (t s : ℂ)
    (hG : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" t) homogeneousRadicalLogCut = if s = 0 then 1 else env "d" + s * t)
    (hEq : homogeneousLogArg E (env "c") (env "d") (env "e") (env "f") t = env "d" + s * t)
    (hS : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" t) homogeneousRadicalLogCut ∈ Complex.slitPlane) :
    s = 0 ∨ homogeneousLogArg E (env "c") (env "d") (env "e") (env "f") t ∈ Complex.slitPlane := by
  by_cases hs : s = 0
  · exact Or.inl hs
  · exact Or.inr (by simpa [hG, hs, hEq] using hS)

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut"
    conditions := [.eq (.var "a") (.int 0), .ne (.var "e") (.int 0), homogeneousRadicalBalance]
    offCutComplex := [homogeneousRadicalLogCut]
    description := "Reduce the homogeneous radical logarithm with the cut only on its moving branch" }

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads : List HeadSemantics := []

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.HoldsOffAllCutsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads])
  · intro E _
    refine homogeneous_guard_thin E _ _ (fun env hc => ?_) (fun env v ha hv => ?_)
    · have h0 := hc _ List.mem_cons_self
      have h1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have K := PowerDerivativeLaws.complexWithHeads E
      exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h0,
        by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h1, by simpa [homogeneousRadicalBalance, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, K.pow_two] using h2⟩
    · have K := PowerDerivativeLaws.complexWithHeads E
      simpa [logRootArgument, DefinedWithPowers, evalWithPowers, K.pow_two, ha] using hv.1.2.2
  · intro E _ env hc t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have hS := (hF.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF.mono fun _ h => h.1
    simp [rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction,
      logRootRatio, logRootArgument, homogeneousRadicalBalance, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one, -eventually_and] at hc hB ⊢
    obtain ⟨ha, he, hb⟩ := hc
    rw [ha] at hB ⊢
    simp only [zero_add] at hB ⊢
    have hR := hB.mono fun _ hv => hv.1
    obtain ⟨s, _, hEq, hG⟩ := homogeneous_guard_near E env t ha he hb hR
    have hCut := homogeneous_guard_log_branch E env t s hG.self_of_nhds.2 hEq.self_of_nhds hS
    refine ⟨hB.mono (fun _ hv => ⟨hv.1, Or.inl hv.2⟩), fun Φ hΦ => ⟨hB, ?_⟩⟩
    have h := homogeneous_log_arg_has_deriv E hEq hCut (V := id) (hasDerivAt_id' t) (k := 1) (by simp)
    simp only [homogeneousLogArg, id_eq, show (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log from rfl] at h hΦ ⊢
    exact (h.fun_sub hΦ).congr_deriv (by ring)

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_complex :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads .complex := .of_off_all_cuts (by decide) rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut : CalculusRule :=
  { rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut with
    id := "integration.rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut"
    legacyId := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.legacyId
    provenance := rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.provenance }

def rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.heads : List HeadSemantics := []

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut_holds_complex :
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.HoldsForAllExponentsWithHeads rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.heads .complex := .of_off_all_cuts (by decide) <|
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut : CalculusRule :=
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut"
    conditions := [.eq (.var "a") (.int 0), .ne (.var "e") (.int 0), homogeneousRadicalBalance, .ne (.app2 .add (.var "m") (.int 1)) (.int 0)]
    offCutComplex := [homogeneousRadicalLogCut]
    description := "Reduce the homogeneous radical logarithm with the cut only on its moving branch" }

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads : List HeadSemantics := []

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.HoldsOffAllCutsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads .complex := by
  apply holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide) (by simp [AllHeadsHaveMeaning, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads])
  · intro E _
    refine homogeneous_guard_thin E _ _ (fun env hc => ?_) (fun env v ha hv => ?_)
    · have h0 := hc _ List.mem_cons_self
      have h1 := hc _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have h2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have K := PowerDerivativeLaws.complexWithHeads E
      exact ⟨by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h0,
        by simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using h1, by simpa [homogeneousRadicalBalance, ConditionHoldsWithPowers, DefinedWithPowers,
        evalWithPowers, K.pow_two] using h2⟩
    · have K := PowerDerivativeLaws.complexWithHeads E
      simpa [logRootArgument, DefinedWithPowers, evalWithPowers, K.pow_two, ha] using hv.2.1.2.2
  · intro E _ env hc t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have hS := (hF.self_of_nhds.2 _ List.mem_cons_self).2
    have hB := hF.mono fun _ h => h.1
    simp [rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction,
      logRootRatio, logRootArgument, homogeneousRadicalBalance, ConditionHoldsWithPowers, DefinedWithPowers,
      evalWithPowers, assignmentWithIntegralValues, K.pow_two, K.pow_neg_one, -eventually_and] at hc hB ⊢
    obtain ⟨ha, he, hb, hm⟩ := hc
    rw [ha] at hB ⊢
    simp only [zero_add] at hB ⊢
    have hR := hB.mono fun _ hv => hv.2.1
    obtain ⟨s, _, hEq, hG⟩ := homogeneous_guard_near E env t ha he hb hR
    have hCut := homogeneous_guard_log_branch E env t s hG.self_of_nhds.2 hEq.self_of_nhds hS
    have ht := hB.self_of_nhds
    have hW := K.hasDerivAt_affine_pow_div (a := 0) (b := env "g") (t := t) (p := env "m") (by simpa using ht.1)
    simp only [zero_add] at hW
    let W : ℂ → ℂ := fun x => (PowerExtension.complexWithHeads E).pow (env "g" * x) (env "m")
    change HasDerivAt W _ t at hW
    have hgt := K.ne_zero _ _ ht.1
    have hV : HasDerivAt (fun x => x * W x * (env "m" + 1)⁻¹) (W t) t := by
      refine (((hasDerivAt_id' t).fun_mul hW).mul_const _).congr_deriv ?_
      simp only [← show W t = (PowerExtension.complexWithHeads E).pow (env "g" * t) (env "m") from rfl]
      field_simp [left_ne_zero_of_mul hgt, right_ne_zero_of_mul hgt, hm]
      ring
    have h := homogeneous_log_arg_has_deriv E hEq hCut hV (k := W t * (env "m" + 1)⁻¹) (by ring)
    refine ⟨hB.mono (fun _ hv => ⟨⟨⟨hv.1, .inl hm⟩, hv.2.1⟩, hv.2.1, .inl hv.2.2⟩), fun Φ hΦ =>
      ⟨hB.mono (fun _ hv => ⟨⟨hv.1, .inl hm⟩, hv.2⟩), ?_⟩⟩
    simp only [homogeneousLogArg, W, show (FieldInterpretation.complex.withHeadInterpretation E).ln = Complex.log from rfl] at h hΦ ⊢
    exact (h.fun_sub hΦ).congr_deriv (by ring)

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_complex :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut.heads .complex := .of_off_all_cuts (by decide) rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut : CalculusRule :=
  { rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut with
    id := "integration.rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut"
    legacyId := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.legacyId
    provenance := rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopy.provenance }

def rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.heads : List HeadSemantics := []

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut_holds_complex :
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.HoldsForAllExponentsWithHeads rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut.heads .complex := .of_off_all_cuts (by decide) <|
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_holds_off_all_cuts

def homogeneousRadicalCutSample (k : String) : ℂ :=
  if k = "a" then 0 else if k = "d" ∨ k = "g" then -1 else 1

def HomogeneousRadicalCutInstance (r : CalculusRule) : Prop :=
  (∀ c ∈ r.conditions, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex homogeneousRadicalCutSample c) ∧
    DefinedWithPowers FieldInterpretation.complex PowerExtension.complex (Function.update homogeneousRadicalCutSample "x" (-1))
      (undefinedOnBranchCutsOf r.body r.offCutComplex)

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_instance :
    HomogeneousRadicalCutInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut := by
  norm_num [HomogeneousRadicalCutInstance, homogeneousRadicalCutSample, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut,
    rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReduction, homogeneousRadicalBalance, homogeneousRadicalLogCut, logRootArgument,
    undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut_instance :
    HomogeneousRadicalCutInstance rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut :=
  rubi03_05Rule017LogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_instance

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_instance :
    HomogeneousRadicalCutInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut := by
  norm_num [HomogeneousRadicalCutInstance, homogeneousRadicalCutSample, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut,
    rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionZeroRadicandConstant, rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReduction, homogeneousRadicalBalance, homogeneousRadicalLogCut, logRootArgument,
    undefinedOnBranchCutsOf, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, Expr.closed,
    FieldInterpretation.complex, PowerExtension.complex, ComplexFunctions.sqrt, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

theorem rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut_instance :
    HomogeneousRadicalCutInstance rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionListCopyWithConditionalLogCut :=
  rubi03_05Rule019XPowerTimesLogOfSumOfXAndSqrtQuadraticBinomialReductionWithConditionalLogCut_instance

end OSR.Rubi

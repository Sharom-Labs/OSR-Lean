module

public import OSR.Heads.Nonconstant
public import OSR.Toolkit.BranchCutLogarithm
public import OSR.Toolkit.ReductionDerivative
public import OSR.Toolkit.ReductionFormula
import Mathlib.Analysis.Complex.OpenMapping
import OSR.Toolkit.LawsWithHeads

@[expose] public section

/-!
# Functions that are not constant near any point

What `osr1#nonconstant[u]` gives for the branch cuts of a rule with an arbitrary function `u`: over ℂ a
differentiable `u` that is not constant near `t` has a nonzero derivative at the other points near `t`
(`Varies`), so the points where `u` is on a cut contain no open region; over ℝ an interval remains on
which `u` is inside the domain of the inverse function.
-/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- `I` reads `osr1#nonconstant[u]`: `u` is not constant near any point near which it is defined. -/
def NonconstantHeadHasItsMeaning {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜) : Prop :=
  ∀ u, I.ext.pred Heads.nonconstantSymbol [u] [] ↔
    ∀ t, (∀ᶠ v in 𝓝 t, u.dom v) → ¬∀ᶠ v in 𝓝 t, u.val v = u.val t

theorem nonconstantHeadHasItsMeaning_real {E : HeadInterpretation ℝ} {l : List HeadSemantics} (hl : Heads.nonconstant ∈ l)
    (hE : E.Admits HeadSemantics.real l) : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E) :=
  fun u => hE _ hl _ rfl [u] []

theorem nonconstantHeadHasItsMeaning_complex {E : HeadInterpretation ℂ} {l : List HeadSemantics} (hl : Heads.nonconstant ∈ l)
    (hE : E.Admits HeadSemantics.complex l) : NonconstantHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E) :=
  fun u => hE _ hl _ rfl [u] []

/-! ### Over ℂ -/

/-- A function that is differentiable near `t` is constant near `t`, or varies there. -/
theorem HasNonzeroDerivativeNear.of_not_eventually_const {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : HasNonzeroDerivativeNear t u := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ht : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  have ha : AnalyticAt ℂ (deriv u) t := (hD.analyticAt (Metric.isOpen_ball.mem_nhds ht)).deriv
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
  · refine absurd ?_ hn
    obtain ⟨s, hs, hb'⟩ := Metric.eventually_nhds_iff_ball.1 (h.and hd)
    filter_upwards [Metric.ball_mem_nhds t hs] with v hv
    exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t s).isPreconnected
      (fun w hw => (hb' w hw).2.differentiableWithinAt) (fun w hw => (hb' w hw).1) hv
      (Metric.mem_ball_self hs)
  · exact ⟨deriv u, (Filter.Eventually.and (nhdsWithin_le_nhds hd) h).mono fun v hv => ⟨hv.1.hasDerivAt, hv.2⟩⟩

/-- Then `u v` is not `a` at the other points near `t`. -/
theorem eventually_ne_of_nonconstant {u : ℂ → ℂ} {t : ℂ}
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v) (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) (a : ℂ) :
    ∀ᶠ v in 𝓝[≠] t, u v ≠ a := by
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ha : AnalyticAt ℂ u t :=
    hD.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  refine (ha.eventually_eq_or_eventually_ne analyticAt_const).resolve_left fun h => hn ?_
  exact h.mono fun v hv => hv.trans h.self_of_nhds.symm

/-- `1 + u²` varies with a differentiable `u` that is not constant. -/
theorem HasNonzeroDerivativeNear.one_add_sq {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : HasNonzeroDerivativeNear t fun v => 1 + u v ^ 2 := by
  obtain ⟨u', h⟩ := of_not_eventually_const hd hn
  refine ⟨fun v => 2 * u v * u' v, ?_⟩
  filter_upwards [h, eventually_ne_of_nonconstant hd hn 0] with v hv h0
  refine ⟨((hv.1.fun_pow 2).const_add 1).congr_deriv (by norm_num),
    mul_ne_zero (mul_ne_zero two_ne_zero h0) hv.2⟩

/-- `1 + (1/u)²` varies with a differentiable `u` that is not constant and not zero. -/
theorem HasNonzeroDerivativeNear.one_add_inv_sq {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) (h0 : ∀ᶠ v in 𝓝 t, u v ≠ 0) :
    HasNonzeroDerivativeNear t fun v => 1 + (u v)⁻¹ ^ 2 := by
  refine one_add_sq (hd.and h0 |>.mono fun v hv => hv.1.fun_inv hv.2) fun h => hn ?_
  exact h.mono fun v hv => inv_injective hv

/-- A nonconstant differentiable `u` whose values near `t`, except perhaps at `t`, are off the cut is off
the cut at `t` too. -/
theorem mem_slitPlane_of_punctured {u : ℂ → ℂ} {t : ℂ} (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v)
    (h0 : u t ≠ 0) (h : ∀ᶠ v in 𝓝[≠] t, u v ∈ Complex.slitPlane) : u t ∈ Complex.slitPlane := by
  by_contra hs
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 hd
  have hD : DifferentiableOn ℂ u (Metric.ball t r) := fun v hv => (hb v hv).differentiableWithinAt
  have ha : AnalyticAt ℂ u t :=
    hD.analyticAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
  rcases AnalyticAt.eventually_constant_or_nhds_le_map_nhds ha with hc | hc
  · obtain ⟨v, hv, hv'⟩ := ((hc.filter_mono nhdsWithin_le_nhds).and h).exists
    exact hs (hv ▸ hv')
  · have h1 : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = u t := by
      filter_upwards [eventually_nhdsWithin_iff.1 h] with v hv
      by_cases hvt : v = t
      · exact .inr (by rw [hvt])
      · exact .inl (hv hvt)
    have h2 : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = u t := hc h1
    have h3 : Tendsto (fun s : ℝ => (s : ℂ) * u t) (𝓝 1) (𝓝 (u t)) := by
      simpa using (Complex.continuous_ofReal.mul_const (u t)).tendsto 1
    obtain ⟨s, hs1, hs2⟩ := (((h3.eventually h2).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : Set.Ioi (1 : ℝ) ∈ 𝓝[>] 1)).exists
    have hs0 : (0 : ℝ) < s := zero_lt_one.trans hs2
    rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
    rcases hs1 with hs1 | hs1
    · rw [Complex.mem_slitPlane_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul, hs.2] at hs1
      rcases hs1 with hs1 | hs1
      · exact absurd hs1 (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos hs0.le hs.1))
      · exact hs1 (mul_zero _)
    · have h4 : (s : ℂ) = 1 := mul_right_cancel₀ h0 (hs1.trans (one_mul _).symm)
      exact absurd (Complex.ofReal_injective (h4.trans Complex.ofReal_one.symm)) hs2.ne'

/-- A differentiable `u` with `(1 - u)² = (1 - 2/(1 + k v))²`, as in RUBI's rules for `arctanh(c x)`, is not
constant near any point. -/
theorem HasNonzeroDerivativeNear.of_sq_eq {u : ℂ → ℂ} {t k : ℂ} (hk : k ≠ 0)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ u v) (h1 : ∀ᶠ v in 𝓝 t, 1 + k * v ≠ 0)
    (h : ∀ᶠ v in 𝓝 t, (1 - u v) ^ 2 = (1 - 2 * (1 + k * v)⁻¹) ^ 2) : HasNonzeroDerivativeNear t u := by
  refine .of_not_eventually_const hd fun hc => ?_
  have hf : ∀ v, 1 + k * v ≠ 0 →
      HasDerivAt (fun v => 1 - 2 * (1 + k * v)⁻¹) (2 * (k * ((1 + k * v)⁻¹) ^ 2)) v := fun v hv => by
    refine (((((hasDerivAt_id' v).const_mul k).const_add 1).fun_inv hv).const_mul 2
      |>.const_sub 1).congr_deriv ?_
    field_simp
  have h2 : ∀ᶠ v in 𝓝 t, (1 - 2 * (1 + k * v)⁻¹) ^ 2 = (1 - u t) ^ 2 := by
    filter_upwards [h, hc] with v hv hcv
    rw [← hv, hcv]
  have h3 : ∀ᶠ v in 𝓝 t, k * v = 1 := by
    filter_upwards [eventually_eventually_nhds.2 h2, h1] with v hv hv1
    have h4 := ((hf v hv1).fun_pow 2).unique ((hasDerivAt_const v _).congr_of_eventuallyEq hv)
    have h5 : 1 - 2 * (1 + k * v)⁻¹ = 0 := by
      have h6 : 2 * (k * ((1 + k * v)⁻¹) ^ 2) ≠ 0 :=
        mul_ne_zero two_ne_zero (mul_ne_zero hk (pow_ne_zero _ (inv_ne_zero hv1)))
      simpa [h6, hk, hv1] using h4
    field_simp at h5
    linear_combination h5
  have h7 := (((hasDerivAt_id' t).const_mul k).unique
    ((hasDerivAt_const t 1).congr_of_eventuallyEq h3))
  exact hk (by simpa using h7)

/-- For `a ≠ 0`, `a v` is not an integer at the other points near `t`. -/
theorem eventually_mul_ne_int {a : ℂ} (ha : a ≠ 0) (t : ℂ) :
    ∀ᶠ v in 𝓝[≠] t, ¬∃ k : ℤ, a * v = k := by
  have hd : ∀ v, HasDerivAt (fun v => Complex.exp (2 * Real.pi * Complex.I * (a * v)))
      (Complex.exp (2 * Real.pi * Complex.I * (a * v)) * (2 * Real.pi * Complex.I * (a * 1))) v :=
    fun v => (((hasDerivAt_id' v).const_mul a).const_mul _).cexp
  have h := eventually_ne_of_nonconstant (t := t) (.of_forall fun v => (hd v).differentiableAt)
    (fun hc => by
      have h1 := (hd t).unique ((hasDerivAt_const t _).congr_of_eventuallyEq hc)
      exact mul_ne_zero (Complex.exp_ne_zero _)
        (mul_ne_zero Complex.two_pi_I_ne_zero (mul_ne_zero ha one_ne_zero)) h1) 1
  refine h.mono fun v hv => fun ⟨k, hk⟩ => hv ?_
  rw [hk, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-! ### What holds in `complexAwayFromLogCut` -/

theorem DerivativeHeadHasItsMeaning.complex_away_from_log_cut {E : HeadInterpretation ℂ} (h : DerivativeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E)) :
    DerivativeHeadHasItsMeaning (complexAwayFromLogCut E) := ⟨h.val, h.dom⟩

theorem DifferentiableHeadHasItsMeaning.complex_away_from_log_cut {E : HeadInterpretation ℂ}
    (h : DifferentiableHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E)) : DifferentiableHeadHasItsMeaning (complexAwayFromLogCut E) := h

theorem AgreeHeadHasItsMeaning.complex_away_from_log_cut {E : HeadInterpretation ℂ} (h : AgreeHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E)) :
    AgreeHeadHasItsMeaning (complexAwayFromLogCut E) := h

theorem inverseFunctionDerivativeLaws_complexAwayFromLogCut (E : HeadInterpretation ℂ) : InverseFunctionDerivativeLaws (complexAwayFromLogCut E) :=
  let L := inverseFunctionDerivativeLaws_complexWithHeads E
  ⟨L.root_sq, L.root, L.root_nhds, L.arctanh_ne, L.arctanh, L.arctanh_nhds, L.arcsinh_root, L.arcsinh,
    L.arcsinh_nhds, L.arccos_iff, L.arcsin_root, L.arcsin, L.arccos, L.arcsin_nhds, L.arcsin_ne⟩

theorem HasDifferentiableInverseOn.ln_off_log (E : HeadInterpretation ℂ) : HasDifferentiableInverseOn (complexAwayFromLogCut E).ln (complexAwayFromLogCut E).lnDefined :=
  ⟨Complex.exp, fun _ hz => ⟨Complex.exp_log (Complex.slitPlane_ne_zero hz),
    Complex.differentiableAt_exp⟩⟩

theorem HasDifferentiableInverseOn.arctan_off_log (E : HeadInterpretation ℂ) :
    HasDifferentiableInverseOn (complexAwayFromLogCut E).arctan (complexAwayFromLogCut E).arctanDefined := by
  refine ⟨Complex.tan, fun z hz => ?_⟩
  have h0 : 1 + z ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hz
  have h1 : Complex.tan (ComplexFunctions.arctan z) = z :=
    ComplexFunctions.tan_arctan (fun h => h0 (by rw [h, Complex.I_sq]; ring))
      (fun h => h0 (by rw [h, neg_sq, Complex.I_sq]; ring))
  refine ⟨h1, Complex.differentiableAt_tan.2 fun hc => ?_⟩
  change Complex.cos (ComplexFunctions.arctan z) = 0 at hc
  have h2 : z = 0 := by rw [← h1, Complex.tan, hc, div_zero]
  rw [h2, show ComplexFunctions.arctan 0 = 0 by simp [ComplexFunctions.arctan_zero], Complex.cos_zero] at hc
  exact one_ne_zero hc

/-- `arctan(z)` has a value where `1 + z² ≠ 0`. -/
theorem one_add_sq_ne {E : HeadInterpretation ℂ} {z : ℂ} (h : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined z) :
    1 + z ^ 2 ≠ 0 :=
  Complex.slitPlane_ne_zero h

theorem arctan_defined_inv {E : HeadInterpretation ℂ} {z : ℂ}
    (h : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined ((PowerExtension.complexWithHeads E).pow z (-1))) :
    (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined z⁻¹ := by
  rw [← Complex.cpow_neg_one]; exact h

theorem arctan_defined_inv_complexAwayFromLogCut {E : HeadInterpretation ℂ} {z : ℂ}
    (h : (complexAwayFromLogCut E).arctanDefined ((powerAwayFromLogCut E).pow z (-1))) : (complexAwayFromLogCut E).arctanDefined z⁻¹ := by
  rw [← Complex.cpow_neg_one]; exact h

theorem one_add_sq_ne_zero_of_one_add_inv_sq_ne_zero {z : ℂ} (h0 : z ≠ 0) (h : 1 + z⁻¹ ^ 2 ≠ 0) : 1 + z ^ 2 ≠ 0 :=
  fun h1 => h (by field_simp; linear_combination h1)

theorem differentiableAt_ln_complexAwayFromLogCut {E : HeadInterpretation ℂ} {u : ℂ → ℂ} {v : ℂ} (h : (complexAwayFromLogCut E).lnDefined (u v))
    (hd : DifferentiableAt ℂ u v) : DifferentiableAt ℂ (fun w => (complexAwayFromLogCut E).ln (u w)) v :=
  (((LogDerivativeLaws.complex_away_from_log_cut E).ln _ h).comp v hd.hasDerivAt).differentiableAt

theorem differentiableAt_arctan_complexAwayFromLogCut {E : HeadInterpretation ℂ} {u : ℂ → ℂ} {v : ℂ}
    (h : (complexAwayFromLogCut E).arctanDefined (u v)) (hd : DifferentiableAt ℂ u v) :
    DifferentiableAt ℂ (fun w => (complexAwayFromLogCut E).arctan (u w)) v :=
  (((ArctanDerivativeLaws.complex_away_from_log_cut E).arctan _ h).comp v hd.hasDerivAt).differentiableAt

/-! ### Changing the conditions of a rule -/

/-- For each `(u, g)` in `l`, the conditions named in `names` on `u + 0 g`: that is `u`, with a value only
where `g` has one too. -/
def predicateConditionsOnFunctions (names : List OpenMathSymbol) (l : List (Expr × Expr)) : List Condition :=
  l.flatMap fun (u, g) => names.map fun n => .pred n "x" (.args [.app2 .add u
    (.app2 .mul (.int 0) g)]) (.args [])

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {x : String} {cs cs' : List Condition} {F G : Expr} {ints : List (String × Expr)}

/-- More conditions. -/
theorem antiderivativeHoldsForAllExponents_append_conditions (h : AntiderivativeHoldsForAllExponents I P x cs F G) :
    AntiderivativeHoldsForAllExponents I P x (cs ++ cs') F G :=
  fun env hc => h env fun c hm => hc c (List.mem_append_left _ hm)

theorem reductionHoldsForAllExponents_append_conditions (h : ReductionHoldsForAllExponents I P x cs F G ints) :
    ReductionHoldsForAllExponents I P x (cs ++ cs') F G ints :=
  fun env hc => h env fun c hm => hc c (List.mem_append_left _ hm)

/-- A rule holds under conditions that imply its own wherever the integrand is defined. -/
theorem reductionHoldsForAllExponents_of_conditions_imp (h : ReductionHoldsForAllExponents I P x cs F G ints)
    (hc : ∀ env : String → 𝕜, (∀ c ∈ cs', ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) :
    ReductionHoldsForAllExponents I P x cs' F G ints :=
  fun env h' t ht => h env (hc env h' t ht) t ht

theorem sharedIntegralReductionHoldsForAllExponents_of_conditions_imp (h : SharedIntegralReductionHoldsForAllExponents I P x cs F G ints)
    (hc : ∀ env : String → 𝕜, (∀ c ∈ cs', ConditionHoldsWithPowers I P env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env x v) F) → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) :
    SharedIntegralReductionHoldsForAllExponents I P x cs' F G ints :=
  fun env h' t ht => h env (hc env h' t ht) t ht
end

/-! ### Rules whose residual integrals share a constant -/

/-- `reductionHoldsForAllExponents_awayFromBranchCuts` for this shape. -/
theorem sharedIntegralReductionHoldsForAllExponents_off_cuts_of_complexAwayFromLogCut {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F G : Expr}
    {es : List Expr} {ints : List (String × Expr)} (hF : hasLogarithmFreeBinderBodies F = true)
    (hG : hasLogarithmFreeBinderBodies G = true) (hi : ∀ i ∈ ints, hasLogarithmFreeBinderBodies i.2 = true) (hl : allLogarithmArgumentsAreListed es F = true)
    (hcs : ∀ c ∈ cs, isLogarithmFreeCondition c = true)
    (h : SharedIntegralReductionHoldsForAllExponents (complexAwayFromLogCut E) (powerAwayFromLogCut E) x cs F G ints) :
    SharedIntegralReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs
      (undefinedOnBranchCutsOf F es) G ints := by
  intro env hc t ht Φ hΦ
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv
  obtain ⟨h1, h2, h3⟩ := h env (fun c hm => conditionHoldsWithPowers_complexAwayFromLogCut (hcs c hm) (hc c hm)) t
    (ht'.mono fun v hv => (definedWithPowers_and_arguments_complexAwayFromLogCut_of_listed (fun e he => (hv.2 e he).2) F).1 hF hl hv.1) Φ
      fun i him => by rw [evalWithPowers_complexAwayFromLogCut i.2]; exact hΦ i him
  refine ⟨fun i him => (h1 i him).mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut i.2).1 (hi i him),
    h2.mono fun v => (definedWithPowers_and_arguments_of_complexAwayFromLogCut G).1 hG, ?_⟩
  simp only [evalWithPowers_complexAwayFromLogCut] at h3
  simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h3

/-- `holdsOffAllCutsWithHeads_awayFromBranchCuts` for this shape. -/
theorem holdsOffAllCutsWithHeads_shared_integrals_off_branch_cuts {hs : List HeadSemantics} {r : CalculusRule}
    (hr : (decide (r.shape = .antiderivShared) && r.excluded.isEmpty && !r.offCutComplex.isEmpty &&
      hasLogarithmFreeBinderBodies r.body && hasLogarithmFreeBinderBodies r.result && r.integrals.all (hasLogarithmFreeBinderBodies ·.2) &&
      allLogarithmArgumentsAreListed r.offCutComplex r.body && r.conditions.all isLogarithmFreeCondition) = true)
    (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → SharedIntegralReductionHoldsForAllExponents (complexAwayFromLogCut E)
      (powerAwayFromLogCut E) r.x r.conditions r.body r.result r.integrals) : r.HoldsOffAllCutsWithHeads hs .complex := by
  refine ⟨hsup, fun E hE => ?_⟩
  have h1 := hthin E hE
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff,
    Bool.not_eq_true', List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hs, hex⟩, hne⟩, hF⟩, hG⟩, hi⟩, hl⟩, hcs⟩ := hr
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · simp [hes] at hne
  · rw [hes] at h1 hl
    refine ⟨h1, ?_⟩
    simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hs]
    exact sharedIntegralReductionHoldsForAllExponents_off_cuts_of_complexAwayFromLogCut hF hG hi hl hcs (h E hE)

/-! ### Over ℝ -/

/-- A continuous `u` with values in `[a, b]` that is not constant near `t` has values in `(a, b)` on an
interval next to `t`. -/
theorem frequently_mem_Ioo {u : ℝ → ℝ} {t a b : ℝ} (hab : a < b)
    (hc : ∀ᶠ v in 𝓝 t, ContinuousAt u v) (hu : ∀ᶠ v in 𝓝 t, a ≤ u v ∧ u v ≤ b)
    (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, a < u v ∧ u v < b := by
  have key : ∃ᶠ s in 𝓝 t, a < u s ∧ u s < b := by
    have h0 := hu.self_of_nhds
    have hct := hc.self_of_nhds
    have hn' : ∃ᶠ s in 𝓝 t, u s ≠ u t := Filter.not_eventually.1 hn
    rcases h0.1.eq_or_lt with h | h
    · refine (hn'.and_eventually (hu.and (hct.eventually (gt_mem_nhds (h ▸ hab))))).mono
        fun s hs => ⟨lt_of_le_of_ne hs.2.1.1 fun e => hs.1 (e ▸ h ▸ rfl), hs.2.2⟩
    rcases h0.2.eq_or_lt with h' | h'
    · refine (hn'.and_eventually (hu.and (hct.eventually (lt_mem_nhds h)))).mono
        fun s hs => ⟨hs.2.2, lt_of_le_of_ne hs.2.1.2 fun e => hs.1 (e.trans h'.symm)⟩
    · exact (hct.eventually (Ioo_mem_nhds h h')).frequently
  exact (key.and_eventually hc).mono fun s hs => hs.2.eventually (Ioo_mem_nhds hs.1.1 hs.1.2)

/-- The same for values in `[a, ∞)`. -/
theorem frequently_lt {u : ℝ → ℝ} {t a : ℝ} (hc : ∀ᶠ v in 𝓝 t, ContinuousAt u v)
    (hu : ∀ᶠ v in 𝓝 t, a ≤ u v) (hn : ¬∀ᶠ v in 𝓝 t, u v = u t) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, a < u v := by
  have hn' : ∃ᶠ s in 𝓝 t, u s ≠ u t := Filter.not_eventually.1 hn
  have key : ∃ᶠ s in 𝓝 t, a < u s := by
    rcases hu.self_of_nhds.eq_or_lt with h | h
    · exact (hn'.and_eventually hu).mono fun s hs =>
        lt_of_le_of_ne hs.2 fun e => hs.1 (e ▸ h)
    · exact (hc.self_of_nhds.eventually (lt_mem_nhds h)).frequently
  exact (key.and_eventually hc).mono fun s hs => hs.2.eventually (lt_mem_nhds hs.1)

/-- `InterpretationLaws.reduction_holds_near_point` off the branch cuts `es` over ℝ: the proof may use that every `e` in `es` is
positive around the point. -/
theorem InterpretationLaws.reduction_near_cut {E : HeadInterpretation ℝ}
    (L : InterpretationLaws (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)) {cs : List Condition} {F G : Expr}
    {es : List Expr} {ints : List (String × Expr)} (G' : Expr)
    (hG : symbolicDerivative "x" (ints.map (·.1)) G = some G')
    (hx : "x" ∉ ints.map (·.1) ∧ exponentsAreFreeOfVariable "x" G = true)
    (h : ∀ env : String → ℝ, AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env cs → ∀ x : ℝ,
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) F →
      (∀ᶠ v in 𝓝 x, TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) F) →
      (∀ᶠ v in 𝓝 x, ∀ e ∈ es, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        (Function.update env "x" v) e ∧
          0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) e) →
        AllIntegrandsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) ints ∧
          (TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
              (assignmentWithIntegrals (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G ∧
            IsDifferentiableTerm (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x"
              (assignmentWithIntegrals (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G) ∧
            exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
              (assignmentWithIntegrals (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x)
                (Function.update env "x" x) ints) G' =
              exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" x) F) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs (undefinedOnBranchCutsOf F es) G ints := by
  have key : ∀ ρ, TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ (undefinedOnBranchCutsOf F es) →
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ F ∧ ∀ e ∈ es,
        DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ e ∧
          0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) ρ e := fun ρ hd =>
    ((definedWithPowers_undefinedOnBranchCutsOf_real F es).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.2 hd)).imp_left (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).2.1
  refine L.reduction_holds_near_point G' hG hx fun env hc x hF hN => ?_
  have h1 := h env hc x (key _ hF).1 (hN.mono fun v hv => (key _ hv).1)
    (hN.mono fun v hv => (key _ hv).2)
  exact ⟨h1.1, h1.2.1, h1.2.2.trans (by rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ F).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff _ (undefinedOnBranchCutsOf F es)).1, evalWithPowers_undefinedOnBranchCutsOf])⟩

end OSR.Toolkit

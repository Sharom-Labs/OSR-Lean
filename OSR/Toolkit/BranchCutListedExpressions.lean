module

public import OSR.Toolkit.BranchCuts
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.PiecewiseLinearRoots

/-!
# Listed expressions of a rule away from its branch cuts

The listed expressions of a rule need a value only near a point, not at it, and a proof may use that they are defined.
With the derivatives of `arctan (N/D)` and `arctanh (N/D)` off the cut of `1 ± (N/D)²`.
-/

@[expose] public section

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- A polynomial that is not zero is not zero at the values of a varying function near `t`. -/
theorem HasNonzeroDerivativeNear.eventually_eval_ne_zero {f : ℂ → ℂ} {t : ℂ} (hf : HasNonzeroDerivativeNear t f)
    (hd : ∀ᶠ v in 𝓝 t, DifferentiableAt ℂ f v) (P : Polynomial ℂ) (z : ℂ) (hP : P.eval z ≠ 0) :
    ∀ᶠ v in 𝓝[≠] t, P.eval (f v) ≠ 0 := by
  have P0 : P ≠ 0 := fun h => hP (by simp [h])
  have hn : ¬∀ᶠ v in 𝓝 t, f v = f t := hf.not_const _
  have h : ∀ᶠ v in 𝓝[≠] t, ∀ a ∈ P.roots.toFinset, f v ≠ a :=
    (Finset.eventually_all _).2 fun a _ => eventually_ne_of_nonconstant hd hn a
  filter_upwards [h] with v hv h0
  exact hv _ (by simpa [P0] using h0) rfl

/-- A function with a nonzero derivative, composed with a function that varies. -/
theorem HasNonzeroDerivativeNear.of_eventually_comp {f g g' h : ℂ → ℂ} {t : ℂ} (hf : HasNonzeroDerivativeNear t f)
    (hg : ∀ᶠ v in 𝓝[≠] t, HasDerivAt g (g' (f v)) (f v) ∧ g' (f v) ≠ 0) (e : ∀ᶠ v in 𝓝[≠] t, h v = g (f v)) :
    HasNonzeroDerivativeNear t h := by
  obtain ⟨f', hf⟩ := hf
  refine ⟨fun v => g' (f v) * f' v, ?_⟩
  filter_upwards [hf, hg, eventually_eventually_nhdsWithin.2 e, self_mem_nhdsWithin] with v h1 h2 h3 h4
  rw [isOpen_compl_singleton.nhdsWithin_eq h4] at h3
  exact ⟨(h2.1.comp v h1.1).congr_of_eventuallyEq h3, mul_ne_zero h2.2 h1.2⟩

/-- `branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane` where the listed expressions vary near a point and
may have no value at the point itself. -/
theorem branchCutsAreThin_of_defined_near_and_varying {E : HeadInterpretation ℂ} {x : String} {cs : List Condition} {F : Expr} {es : List Expr}
    (h : ∀ env : String → ℂ,
      (∀ c ∈ cs, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) → ∀ t : ℂ,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env x v) F) → ∀ e ∈ es,
          (∀ᶠ v in 𝓝[≠] t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env x v) e) ∧
          HasNonzeroDerivativeNear t fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) (Function.update env x v) e) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) x cs F es := by
  intro env hc
  induction es with
  | nil => exact fun t ht => (eventually_eventually_nhds.2 ht).frequently
  | cons e es ih =>
    intro t ht
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s, hsU, hs⟩ := frequently_nhds_iff.1 (ih (fun env hc t ht e he => h env hc t ht e (List.mem_cons_of_mem _ he)) t ht) U hU hUo
    have hF := hs.mono fun v hv => ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 hv).1
    obtain ⟨hd, f', hf⟩ := h env hc s hF e List.mem_cons_self
    have h1 : ∀ᶠ p in 𝓝[≠] s, p ∈ U ∧ (∀ᶠ v in 𝓝 p, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env x v) (undefinedOnBranchCutsOf F es)) ∧
        ∀ᶠ v in 𝓝 p, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env x v) e ∧
          HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
            (PowerExtension.complexWithHeads E) (Function.update env x v) e) (f' v) v ∧ f' v ≠ 0 := by
      filter_upwards [nhdsWithin_le_nhds (hUo.mem_nhds hsU), nhdsWithin_le_nhds (eventually_eventually_nhds.2 hs),
        eventually_eventually_nhdsWithin.2 (hd.and hf), self_mem_nhdsWithin] with p h2 h3 h4 h5
      rw [isOpen_compl_singleton.nhdsWithin_eq h5] at h4
      exact ⟨h2, h3, h4⟩
    obtain ⟨p, hpU, hpF, hp⟩ := h1.exists
    obtain ⟨q, hq, hqU, hqF, hqd⟩ := (HasNonzeroDerivativeNear.frequently_slitPlane
      ⟨f', (hp.mono fun v hv => hv.2).filter_mono nhdsWithin_le_nhds⟩ |>.and_eventually
        (Filter.Eventually.and (hUo.mem_nhds hpU) ((eventually_eventually_nhds.2 hpF).and (eventually_eventually_nhds.2 hp)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqF, hqd] with v h4 h5 h6
    refine (definedWithPowers_undefinedOnBranchCutsOf_complex F (e :: es)).2
      ⟨((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 h5).1, fun a ha => ?_⟩
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨h6.1, h4⟩
    · exact ((definedWithPowers_undefinedOnBranchCutsOf_complex F es).1 h5).2 a ha

/-- `holdsForAllExponentsWithHeads_awayFromBranchCuts_of_complex_antiderivative` where the proof may also use that the listed
expressions are defined, for a result that has no value at some points. -/
theorem holdsForAllExponentsWithHeads_awayFromBranchCuts_of_defined_listed {hs : List HeadSemantics} {r : CalculusRule} (hsh : r.shape = .antideriv)
    (hex : r.excluded = []) (hne : r.offCutComplex ≠ []) (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs)
    (hthin : ∀ E : HeadInterpretation ℂ, BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.offCutComplex)
    (h : ∀ (E : HeadInterpretation ℂ) (env : String → ℂ),
      (∀ c ∈ r.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) →
      ∀ t : ℂ, (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.body) →
      (∀ᶠ v in 𝓝 t, ∀ e ∈ r.offCutComplex, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
          (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∧
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env r.x v) e ∈
          Complex.slitPlane) →
      (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update env r.x v) r.result) ∧
        HasDerivAt (fun v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
          (Function.update env r.x v) r.result)
          (evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
            (Function.update env r.x t) r.body) t) :
    r.HoldsForAllExponentsWithHeads hs .complex := by
  refine ⟨hsup, fun E _ => ?_⟩
  have h1 := hthin E
  have h2 := h E
  rcases hes : r.offCutComplex with _ | ⟨e, es⟩
  · exact absurd hes hne
  rw [hes] at h1 h2
  refine ⟨h1, ?_⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.awayFromBranchCuts, hex, CalculusRule.HoldsForIntegrandWithPowers, hsh]
  intro env hc t ht
  have ht' := ht.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex r.body (e :: es)).1 hv
  obtain ⟨h3, h4⟩ := h2 env hc t (ht'.mono fun v hv => hv.1) (ht'.mono fun v hv => hv.2)
  exact ⟨h3, by simpa only [evalWithPowers_undefinedOnBranchCutsOf] using h4⟩

/-- The derivative of `arctan (N/D)` for `ε = 1` and of `arctanh (N/D)` for `ε = -1`. -/
theorem hasDerivAt_quotient_of_mem_slitPlane {F : ℂ → ℂ} {ε : ℂ} (hF : ∀ u, 1 + ε * u ^ 2 ∈ Complex.slitPlane → HasDerivAt F (1 + ε * u ^ 2)⁻¹ u)
    {N D : ℂ → ℂ} {N' D' t : ℂ} (hN : HasDerivAt N N' t) (hD : HasDerivAt D D' t) (D0 : D t ≠ 0)
    (h : 1 + ε * (N t * (D t)⁻¹) ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt (fun v => F (N v * (D v)⁻¹)) ((N' * D t - N t * D') * (D t ^ 2 + ε * N t ^ 2)⁻¹) t := by
  refine ((hF _ h).comp t (hN.fun_mul (hD.fun_inv D0))).congr_deriv ?_
  have h1 : D t ^ 2 + ε * N t ^ 2 = D t ^ 2 * (1 + ε * (N t * (D t)⁻¹) ^ 2) := by field_simp
  have h2 := Complex.slitPlane_ne_zero h
  rw [h1, mul_inv]
  generalize (1 + ε * (N t * (D t)⁻¹) ^ 2)⁻¹ = R
  field_simp
  ring

/-- The derivative of `arctan` off its cut, in the form of the listed expression `1 + 1 * u²`. -/
theorem hasDerivAt_complex_arctan_one_add_one_mul_sq (u : ℂ) (h : 1 + 1 * u ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt Complex.arctan (1 + 1 * u ^ 2)⁻¹ u := by
  rw [one_mul] at h ⊢
  exact (ArctanDerivativeLaws.complex_away_from_log_cut .none).arctan u h

/-- The derivative of `arctanh` off its cut, in the form of the listed expression `1 + -1 * u²`. -/
theorem hasDerivAt_complex_arctanh_one_add_neg_one_mul_sq (u : ℂ) (h : 1 + -1 * u ^ 2 ∈ Complex.slitPlane) :
    HasDerivAt ComplexFunctions.arctanh (1 + -1 * u ^ 2)⁻¹ u :=
  (arctanh_defined_and_hasDerivAt_complex .none h).2

end OSR.Toolkit

module

public import OSR.FractionalPower.LiteralPowers
public import OSR.Toolkit.ReadsDerivative
public import OSR.Toolkit.RewrittenFunctions
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Integration by parts on the written source chart

The composed factor and the coefficient of an arbitrary integration constant must have
the required slopes on the source. These local tests do not require an inner function
to vary and do not erase written residuals or divisors. -/

namespace OSR.Toolkit.ComposedReductionSlopes

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev diffX (A : Expr) : Expr :=
  .bind ⟨"calculus1", "diff"⟩ "x" (.args [A]) (.args [.var "x"])

abbrev zeroOnSource (F D : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) F, D]) .nil

abbrev slopeError (F A C J : Expr) : Expr :=
  .app2 .add (diffX A)
    (.app2 .mul (.int (-1)) (.app2 .add F (.app2 .mul (.int (-1)) (.app2 .mul C J))))

theorem zero_on_source {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F D : Expr} {env : String → 𝕜} {t : 𝕜}
    (rw : ReadsRewrites I) (hc : ConditionHoldsWithPowers I P env (zeroOnSource F D))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) D ∧
      evalWithPowers I P (Function.update env "x" v) D = 0 :=
  (rw _ _ hc.2.2 t (hF.mono fun _ h => ⟨trivial, h⟩)).mono fun _ h =>
    ⟨h.1, h.2.symm.trans (by simp [evalWithPowers])⟩

theorem read_slope {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {A : Expr} {env : String → 𝕜} {t s : 𝕜}
    (K : PowerDerivativeLaws I P) (hA : hasOnlyIntegerLiteralExponents A = true)
    (rd : DerivativeHeadHasItsMeaning I)
    (hd : DefinedWithPowers I P (Function.update env "x" t) (diffX A))
    (hs : evalWithPowers I P (Function.update env "x" t) (diffX A) = s) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) A) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) A) s t := by
  have hB := evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K
    (Function.update env "x" t) "x" (b := A.cons .nil) (by simpa [hasOnlyIntegerLiteralExponents] using hA)
  have hd' : (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) A) ∧
      DifferentiableAt 𝕜 (fun v => evalWithPowers I P (Function.update env "x" v) A) t := by
    simpa [diffX, Expr.args, DefinedWithPowers, DefinedArgumentsWithPowers, DefinedSomewhereWithPowers,
      evalWithPowers, evalArgumentsWithPowers, ← hB, evalBodiesAsFunctionsWithPowers, rd.dom] using hd.2.2
  refine ⟨hd'.1, hd'.2.hasDerivAt.congr_deriv ?_⟩
  simpa [diffX, Expr.args, evalWithPowers, evalArgumentsWithPowers,
    evalBodies, (evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents K _ hA).1.1, rd.val] using hs

theorem reduction_of_derivative_data {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F A C J : Expr} {cs : List Condition}
    (hnA : "I1" ∉ A.varList) (hnC : "I1" ∉ C.varList)
    (data : ∀ (env : String → 𝕜), (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∀ t,
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) →
      let e := Function.update env "x"
      let val v := evalWithPowers I P (e v)
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) A) ∧
      (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) C) ∧
      HasDerivAt (fun v => val v A) (val t F - val t C * val t J) t ∧
      HasDerivAt (fun v => val v C) 0 t) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  intro env hcs t hF
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  obtain ⟨hJ, dA, dC, sA, sC⟩ := data env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    obtain rfl := List.mem_singleton.1 hi
    exact hJ
  have hP := hΦ ("I1", J) (by simp)
  let e' := assignmentWithIntegralValues env ["I1"] Φ "x"
  have fix (v : 𝕜) (B : Expr) (hB : "I1" ∉ B.varList) :=
    evalWithPowers_and_definedWithPowers_congr I P B (ρ := e' v) (ρ' := e v) (by
      intro n hn
      have hh : n ≠ "I1" := fun he => hB (he ▸ hn)
      by_cases hx : n = "x" <;> simp [e, e', assignmentWithIntegralValues, hx, hh])
  have hole (v : 𝕜) : e' v "I1" = Φ "I1" v := by simp [e', assignmentWithIntegralValues]
  refine ⟨dA.mp (dC.mono fun v hvC hvA => ?_), ?_⟩
  · exact ⟨(fix v A hnA).2.1.mpr hvA, (fix v C hnC).2.1.mpr hvC, trivial⟩
  refine ((sA.fun_add (sC.fun_mul hP)).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun v => ?_)
  · change val t F - val t C * val t J + (0 * Φ "I1" t + val t C * val t J) = val t F
    ring
  · change evalWithPowers I P (e' v) A + evalWithPowers I P (e' v) C * e' v "I1" = _
    rw [(fix v A hnA).1.1, (fix v C hnC).1.1, hole]

theorem holds_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F A C J : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource F (slopeError F A C J) ∈ cs) (hc : zeroOnSource F (diffX C) ∈ cs)
    (hlA : hasOnlyIntegerLiteralExponents A = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (hnA : "I1" ∉ A.varList) (hnC : "I1" ∉ C.varList) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  refine reduction_of_derivative_data hnA hnC fun env hcs t hF => ?_
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have hJ : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J := hA.mono fun _ h => h.1.2.2.2.2.2
  have hAt := hA.self_of_nhds
  have hCt := hC.self_of_nhds
  have slope : val t (diffX A) = val t F - val t C * val t J :=
    sub_eq_zero.mp (by simpa [val, e, slopeError, evalWithPowers, sub_eq_add_neg] using hAt.2)
  obtain ⟨dA, sA⟩ := read_slope K hlA rd hAt.1.1 slope
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hCt.1 hCt.2
  exact ⟨hJ, dA, dC, sA, sC⟩

/-- When the residual carries a literal unit coefficient, only the explicit slope needs a guard. -/
theorem holds_on_slope_add_residual {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F A J : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource F (slopeError F A (.int 1) J) ∈ cs)
    (hlA : hasOnlyIntegerLiteralExponents A = true) (hnA : "I1" ∉ A.varList) :
    ReductionHoldsForAllExponents I P "x" cs F (.app2 .add A (.var "I1")) [("I1", J)] := by
  have h : ReductionHoldsForAllExponents I P "x" cs F
      (.app2 .add A (.app2 .mul (.int 1) (.var "I1"))) [("I1", J)] := by
    refine reduction_of_derivative_data hnA (by decide) fun env hcs t hF => ?_
    let e := Function.update env "x"
    let val v := evalWithPowers I P (e v)
    have hA := zero_on_source rw (hcs _ ha) hF
    have hAt := hA.self_of_nhds
    have slope : val t (diffX A) = val t F - val t (.int 1) * val t J :=
      sub_eq_zero.mp (by simpa [val, e, slopeError, evalWithPowers, sub_eq_add_neg] using hAt.2)
    obtain ⟨dA, sA⟩ := read_slope K hlA rd hAt.1.1 slope
    exact ⟨hA.mono (fun _ h' => h'.1.2.2.2.2.2), dA, .of_forall (fun _ => trivial), sA,
      hasDerivAt_const _ _⟩
  simpa only [ReductionHoldsForAllExponents, DefinedWithPowers, evalWithPowers, Int.cast_one,
    and_true, one_mul] using h

/-- If the printed expression works with every integration constant, neither slope can be
    weakened where a residual primitive exists. -/
theorem slopes_of_arbitrary_residual_constant {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {A C J : 𝕜 → 𝕜} {t j f : 𝕜} (hJ : HasDerivAt J j t)
    (h : ∀ k : 𝕜, HasDerivAt (fun v => A v + C v * (J v + k)) f t) :
    HasDerivAt C 0 t ∧ HasDerivAt A (f - C t * j) t := by
  have hC : HasDerivAt C 0 t := (((h 1).fun_sub (h 0)).congr_deriv (sub_self _)).congr_of_eventuallyEq
    (.of_forall fun _ => by ring)
  have hA := (((h 0).fun_sub (hC.fun_mul hJ)).congr_of_eventuallyEq (.of_forall fun _ => by ring))
  exact ⟨hC, hA.congr_deriv (by ring)⟩

abbrev base : Expr := .app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))
abbrev up : Expr := .app2 .add (.var "m") (.int 1)
abbrev scale : Expr := .app2 .mul (.var "d") up
abbrev weight : Expr := .pow base (.var "m")
abbrev raisedWeight : Expr := .pow base up
abbrev recipScale : Expr := .pow scale (.int (-1))
abbrev weightedResult (V : Expr) : Expr := .app2 .mul (.app2 .mul raisedWeight V) recipScale
abbrev weightedSlope (V C J : Expr) : Expr :=
  .app2 .add (weightedResult (diffX V)) (.app2 .mul C J)

theorem holds_weighted_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {V C J : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource (.app2 .mul weight V) (weightedSlope V C J) ∈ cs)
    (hc : zeroOnSource (.app2 .mul weight V) (diffX C) ∈ cs)
    (hm : .ne up (.int 0) ∈ cs) (hd : .ne (.var "d") (.int 0) ∈ cs)
    (hlV : hasOnlyIntegerLiteralExponents V = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (hnA : "I1" ∉ (weightedResult V).varList) (hnC : "I1" ∉ C.varList) :
    ReductionHoldsForAllExponents I P "x" cs (.app2 .mul weight V)
      (.app2 .add (weightedResult V) (.app2 .mul C (.var "I1"))) [("I1", J)] := by
  refine reduction_of_derivative_data hnA hnC fun env hcs t hF => ?_
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have hJ : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) J := hA.mono fun _ h => h.1.2.2
  have hAt := hA.self_of_nhds
  have hCt := hC.self_of_nhds
  obtain ⟨dV, sV⟩ := read_slope K hlV rd hAt.1.1.1.2 rfl
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hCt.1 hCt.2
  have dA : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (e v) (weightedResult V) :=
    hA.mp (dV.mono fun v hV h => ⟨⟨h.1.1.1.1, hV⟩, h.1.1.2⟩)
  refine ⟨hJ, dA, dC, ?_, sC⟩
  have hM : env "m" + 1 ≠ 0 := by simpa [up, ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hm).2.2
  have hD : env "d" ≠ 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers] using (hcs _ hd).2.2
  have hS := mul_ne_zero hD hM
  let U (v : 𝕜) := env "c" + env "d" * v
  have hU : HasDerivAt U (env "d") t := by simpa [U] using ((hasDerivAt_id' t).const_mul (env "d")).const_add (env "c")
  have hP : P.powDefined (U t) (env "m" + 1) := by
    simpa [U, raisedWeight, up, base, e, DefinedWithPowers, evalWithPowers] using hAt.1.1.1.1.2.2
  have dW : HasDerivAt (fun v => P.pow (U v) (env "m" + 1))
      ((env "m" + 1) * P.pow (U t) (env "m") * env "d") t := by
    simpa only [Function.comp_def, add_sub_cancel_right] using (K.deriv _ _ hP).comp t hU
  have slope : P.pow (U t) (env "m" + 1) * val t (diffX V) * (env "d" * (env "m" + 1))⁻¹ +
      val t C * val t J = 0 := by
    simpa [weightedSlope, weightedResult, raisedWeight, recipScale, scale, up, base, U, val, e, evalWithPowers,
      K.pow_neg_one] using hAt.2
  refine (((dW.fun_mul sV).mul_const (env "d" * (env "m" + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · change (((env "m" + 1) * P.pow (U t) (env "m") * env "d") * val t V +
      P.pow (U t) (env "m" + 1) * val t (diffX V)) * (env "d" * (env "m" + 1))⁻¹ =
      P.pow (U t) (env "m") * val t V - val t C * val t J
    have eq₁ : ((env "m" + 1) * P.pow (U t) (env "m") * env "d") * val t V *
        (env "d" * (env "m" + 1))⁻¹ = P.pow (U t) (env "m") * val t V := by field_simp
    rw [add_mul, eq₁, eq_neg_of_add_eq_zero_left slope, sub_eq_add_neg]
  · change evalWithPowers I P (e v) raisedWeight * val v V * evalWithPowers I P (e v) recipScale = _
    simp [raisedWeight, up, base, recipScale, scale, U, e, val, evalWithPowers, K.pow_neg_one]

abbrev sharedResult (V C : Expr) : Expr :=
  .app2 .add (.app2 .mul V (.var "I1")) (.app2 .mul C (.var "I2"))

theorem holds_shared_on_slopes {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {W V C D H G : Expr} {cs : List Condition}
    (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (rw : ReadsRewrites I)
    (ha : zeroOnSource (.app2 .mul W V) (.app2 .add (diffX V) (.app2 .mul C (.app2 .mul D H))) ∈ cs)
    (hc : zeroOnSource (.app2 .mul W V) (diffX C) ∈ cs)
    (hlV : hasOnlyIntegerLiteralExponents V = true) (hlC : hasOnlyIntegerLiteralExponents C = true)
    (holes : ∀ B ∈ [W, V, C, D, H], "I1" ∉ B.varList ∧ "I2" ∉ B.varList)
    (hG : ∀ ρ, (DefinedWithPowers I P ρ G ↔ DefinedWithPowers I P ρ (sharedResult V C)) ∧
      evalWithPowers I P ρ G = evalWithPowers I P ρ (sharedResult V C)) :
    SharedIntegralReductionHoldsForAllExponents I P "x" cs (.app2 .mul W V) G
      [("I1", W), ("I2", .app2 .mul (.app2 .mul (.var "I1") D) H)] := by
  intro env hcs t hF Φ hΦ
  let e := Function.update env "x"
  let val v := evalWithPowers I P (e v)
  let e' := assignmentWithIntegralValues env ["I1", "I2"] Φ "x"
  have fix (v : 𝕜) (B : Expr) (hB : B ∈ [W, V, C, D, H]) :=
    evalWithPowers_and_definedWithPowers_congr I P B (ρ := e' v) (ρ' := e v) (by
      intro n hn
      obtain ⟨h₁, h₂⟩ := holes B hB
      have h1 : n ≠ "I1" := fun he => h₁ (he ▸ hn)
      have h2 : n ≠ "I2" := fun he => h₂ (he ▸ hn)
      by_cases hx : n = "x" <;> simp [e, e', assignmentWithIntegralValues, hx, h1, h2])
  have hole₁ (v : 𝕜) : e' v "I1" = Φ "I1" v := by simp [e', assignmentWithIntegralValues]
  have hole₂ (v : 𝕜) : e' v "I2" = Φ "I2" v := by simp [e', assignmentWithIntegralValues]
  have hA := zero_on_source rw (hcs _ ha) hF
  have hC := zero_on_source rw (hcs _ hc) hF
  have ht := hA.self_of_nhds
  have hSlope : val t (diffX V) = -(val t C * (val t D * val t H)) :=
    eq_neg_of_add_eq_zero_left ht.2
  obtain ⟨dV, sV⟩ := read_slope K hlV rd ht.1.1 hSlope
  obtain ⟨dC, sC⟩ := read_slope K hlC rd hC.self_of_nhds.1 hC.self_of_nhds.2
  have h₁ := hΦ ("I1", W) (by simp)
  have h₂ := hΦ ("I2", .app2 .mul (.app2 .mul (.var "I1") D) H) (by simp)
  change HasDerivAt (Φ "I1") (evalWithPowers I P (e' t) W) t at h₁
  change HasDerivAt (Φ "I2") (e' t "I1" * evalWithPowers I P (e' t) D * evalWithPowers I P (e' t) H) t at h₂
  rw [(fix t W (by simp)).1.1] at h₁
  rw [hole₁, (fix t D (by simp)).1.1, (fix t H (by simp)).1.1] at h₂
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hF.mono fun v hv => (fix v W (by simp)).2.1.mpr hv.1
    obtain rfl := List.mem_singleton.1 hi
    exact hA.mono fun v hv => ⟨⟨trivial, (fix v D (by simp)).2.1.mpr hv.1.2.2.1⟩,
      (fix v H (by simp)).2.1.mpr hv.1.2.2.2⟩
  · exact dV.mp (dC.mono fun v hvC hvV => (hG (e' v)).1.mpr
      ⟨⟨(fix v V (by simp)).2.1.mpr hvV, trivial⟩, (fix v C (by simp)).2.1.mpr hvC, trivial⟩)
  refine (((sV.fun_mul h₁).fun_add (sC.fun_mul h₂)).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun v => ?_)
  · change -(val t C * (val t D * val t H)) * Φ "I1" t + val t V * val t W +
      (0 * Φ "I2" t + val t C * (Φ "I1" t * val t D * val t H)) = val t W * val t V
    ring
  · change evalWithPowers I P (e' v) G = _
    rw [(hG (e' v)).2]
    change evalWithPowers I P (e' v) V * e' v "I1" + evalWithPowers I P (e' v) C * e' v "I2" = _
    rw [hole₁, hole₂, (fix v V (by simp)).1.1, (fix v C (by simp)).1.1]

end OSR.Toolkit.ComposedReductionSlopes

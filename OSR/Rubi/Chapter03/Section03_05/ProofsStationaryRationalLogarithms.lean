module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Rewrites
public import OSR.Rubi.Chapter03.Section03_05.StatedRules001To043AndUnreleasedRule042
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter03.Section03_05.ProofsRules006To010OfPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialByReduction
import OSR.Toolkit.RewrittenFunctions

@[expose] public noncomputable section

/-! By-parts reductions for stationary logarithms of a powered polynomial quotient. -/
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev rationalLogQuotientExpr : Expr := .app2 .mul (.fn "P" (.args [.var "x"]))
  (.pow (.fn "Q" (.args [.var "x"])) (.int (-1)))

/-- Where the written source has values, the polynomial quotient has zero derivative. -/
def rationalLogStationaryChart (source : Expr) : Condition :=
  .pred Heads.rewritesSymbol "x" (.args [.app2 .mul (.int 0) source,
    .bind ⟨"calculus1", "diff"⟩ "x" (.args [rationalLogQuotientExpr]) (.args [.var "x"])]) .nil

private theorem quotient_stationary_at {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {F : Expr} {env : String → 𝕜} {t : 𝕜}
    (rd : DerivativeHeadHasItsMeaning I) (hR : ReadsRewrites I)
    (hc : ConditionHoldsWithPowers I P env (rationalLogStationaryChart F))
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) F) :
    HasDerivAt (fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹) 0 t ∧
      ∀ᶠ v in 𝓝 t, I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹ =
        I.ext.fn "P" [t] * (I.ext.fn "Q" [t])⁻¹ := by
  let u := fun v : 𝕜 => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹
  have h := hR _ _ hc.2.2 t (hF.mono fun _ hv => ⟨trivial, hv⟩)
  have hD : ∀ᶠ v in 𝓝 t, HasDerivAt u 0 v := h.mono fun v hv => by
    have hd := (rd.dom ⟨u, fun w => I.ext.fnDefined "P" [w] ∧ I.ext.fnDefined "Q" [w] ∧
      I.ext.fn "Q" [w] ≠ 0⟩ v).mp (by
        simpa [Expr.args, rationalLogQuotientExpr, evalBodiesAsFunctions, evalArguments, eval, Defined,
          DefinedArguments, evalArgumentsWithPowers, evalWithPowers] using hv.1.2.2)
    have hz : deriv u v = 0 := by
      simpa [Expr.args, rationalLogQuotientExpr, evalWithPowers, evalArgumentsWithPowers, evalBodies,
        evalArguments, eval, rd.val, u] using hv.2.symm
    exact hd.2.hasDerivAt.congr_deriv hz
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp hD
  have ht : t ∈ Metric.ball t r := Metric.mem_ball_self hr
  refine ⟨hD.self_of_nhds, (show ∀ᶠ v in 𝓝 t, v ∈ Metric.ball t r from Metric.ball_mem_nhds t hr).mono fun v hv => ?_⟩
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball t r).isPreconnected
    (fun x hx => (hb hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hb hx).deriv) hv ht

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
private theorem log_pow_stationary_at {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} {u : 𝕜 → 𝕜} {c p t : 𝕜} (K : PowerDerivativeLaws I P)
    (h : p = 0 ∨ (HasDerivAt u 0 t ∧ ∀ᶠ v in 𝓝 t, u v = u t)) :
    ∀ᶠ v in 𝓝 t, I.ln (c * P.pow (u v) p) = I.ln (c * P.pow (u t) p) := by
  rcases h with rfl | ⟨_, hu⟩
  · have h0 : ∀ z, P.pow z 0 = 1 := fun z => by simpa using K.pow_int z 0
    exact .of_forall fun v => by simp only [h0]
  · exact hu.mono fun _ hv => by rw [hv]

/-- With stationary order or quotient, the written logarithm is locally constant. -/
def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm : CalculusRule := { rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := "integration.rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:4"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body)] }

def rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads : List HeadSemantics := Heads.rewrites :: rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads

private theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_of_laws (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hR : ReadsRewrites I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.conditions rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.body rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.result rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.integrals := by
  intro env hcs t hF
  have flat : env "p" = 0 ∨
      (HasDerivAt (fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹) 0 t ∧
        ∀ᶠ v in 𝓝 t, I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹ = I.ext.fn "P" [t] * (I.ext.fn "Q" [t])⁻¹) := by
    have h := hcs (.or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body))
      (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm])
    exact h.elim (fun h => .inl (by simpa only [evalWithPowers, Int.cast_zero] using h.2.2)) (fun h => .inr (quotient_stationary_at rd hR h hF))
  simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, hcRoute⟩ := hcs
  clear hcRoute
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      tauto, ?_⟩⟩
  let u := fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹
  have hl := log_pow_stationary_at (c := c) (u := u) K flat
  let L := P.pow (a + b * I.ln (c * P.pow (u t) p)) n
  have hL : ∀ᶠ v in 𝓝 t, P.pow (a + b * I.ln (c * P.pow (u v) p)) n = L :=
    hl.mono fun v hv => by rw [hv]
  have hA : HasDerivAt (fun v => v * P.pow (a + b * I.ln (c * P.pow (u v) p)) n) L t :=
    ((hasDerivAt_id' t).mul_const L).congr_deriv (one_mul L) |>.congr_of_eventuallyEq
      (hL.mono fun v hv => by simp only [hv])
  have hJ : HasDerivAt (fun v => -(b * n * p * Φ "I1" v)) 0 t := by
    refine (hΦ.const_mul (b * n * p)).fun_neg.congr_deriv ?_
    rcases flat with hp | ⟨hu, _⟩
    · simp [hp]
    · have hz := hu.deriv
      simp [hz]
  simpa only [one_mul, add_zero] using hA.fun_add hJ

theorem rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_complex :
    rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.HoldsForAllExponentsWithHeads rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE =>
    rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (reads_rewrites_complex (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- With stationary order or quotient, the written logarithm is locally constant. -/
def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm : CalculusRule := { rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction with
  id := "integration.rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:6"
  conditions := [.ne (.var "m") (.int (-1)),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body)] }

def rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads : List HeadSemantics := Heads.rewrites :: rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads

private theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_of_laws (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hR : ReadsRewrites I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    ReductionHoldsForAllExponents I P "x" rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.conditions rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.body rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.result rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.integrals := by
  intro env hcs t hF
  have flat : env "p" = 0 ∨
      (HasDerivAt (fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹) 0 t ∧
        ∀ᶠ v in 𝓝 t, I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹ = I.ext.fn "P" [t] * (I.ext.fn "Q" [t])⁻¹) := by
    have h := hcs (.or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.body))
      (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm])
    exact h.elim (fun h => .inl (by simpa only [evalWithPowers, Int.cast_zero] using h.2.2)) (fun h => .inr (quotient_stationary_at rd hR h hF))
  simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "n" = n, env "p" = p at *
  obtain ⟨m1, ⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0, hcRoute⟩ := hcs
  clear hcRoute
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.2.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.2.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.2.1.1.1.1, w.2.1.1.1.2.1, q0 v w.2.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.2.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.2.1.1.1.1, w.2.1.1.1.2.1, q0 t w.2.1.1.1.2.2⟩
  have shift : ∀ v, P.powDefined v n → P.powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have m0 : m + 1 ≠ 0 := fun h => m1 (eq_neg_of_add_eq_zero_left h)
  have shift' : ∀ v, P.powDefined (d + e * v) m → P.powDefined (d + e * v) (m + 1) := fun v h => by
    simpa using K.shift_defined _ _ 1 h
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.2.2
      have h3 := shift' v w.1
      tauto, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := shift' v w.1
      tauto, ?_⟩⟩
  let u := fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹
  have hl := log_pow_stationary_at (c := c) (u := u) K flat
  let L := P.pow (a + b * I.ln (c * P.pow (u t) p)) n
  have hL : ∀ᶠ v in 𝓝 t, P.pow (a + b * I.ln (c * P.pow (u v) p)) n = L :=
    hl.mono fun v hv => by rw [hv]
  have hA := ((Section03_05.hasDerivAt_linear_power_add_one K w.1).mul_const L).mul_const (e * (m + 1))⁻¹
  have hA' : HasDerivAt (fun v => P.pow (d + e * v) (m + 1) *
      P.pow (a + b * I.ln (c * P.pow (u v) p)) n * (e * (m + 1))⁻¹) _ t :=
    hA.congr_of_eventuallyEq (hL.mono fun v hv => by simp only [hv])
  have hJ : HasDerivAt (fun v => -(b * n * p * (e * (m + 1))⁻¹ * Φ "I1" v)) 0 t := by
    refine (hΦ.const_mul (b * n * p * (e * (m + 1))⁻¹)).fun_neg.congr_deriv ?_
    rcases flat with hp | ⟨hu, _⟩
    · simp [hp]
    · have hz := hu.deriv
      simp [hz]
  refine (hA'.fun_add hJ).congr_deriv ?_
  dsimp [L, u]
  simp only [add_zero]
  field_simp

theorem rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_complex :
    rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.HoldsForAllExponentsWithHeads rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads, Heads.isPolynomial, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE =>
    rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) hE)
      (reads_rewrites_complex (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm.heads, rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction.heads]) _ rfl [f] [])⟩

/-- With stationary order or quotient, the written logarithm is locally constant. -/
def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm : CalculusRule := { rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts with
  id := "integration.rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:35"
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .or (.eq (.var "n") (.int 0)) (rationalLogStationaryChart rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.body)] }

def rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads : List HeadSemantics := Heads.rewrites :: rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads

private theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm_holds_of_laws (K : PowerDerivativeLaws I P) (rd : DerivativeHeadHasItsMeaning I) (hR : ReadsRewrites I)
    (hpoly : ∀ f, I.ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f) :
    SharedIntegralReductionHoldsForAllExponents I P "x" rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.conditions rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.body rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.result rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.integrals := by
  intro env hcs t hF
  have flat : env "n" = 0 ∨
      (HasDerivAt (fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹) 0 t ∧
        ∀ᶠ v in 𝓝 t, I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹ = I.ext.fn "P" [t] * (I.ext.fn "Q" [t])⁻¹) := by
    have h := hcs (.or (.eq (.var "n") (.int 0)) (rationalLogStationaryChart rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.body))
      (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm])
    exact h.elim (fun h => .inl (by simpa only [evalWithPowers, Int.cast_zero] using h.2.2)) (fun h => .inr (quotient_stationary_at rd hR h hF))
  simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
    DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "e" = e, env "n" = n at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, hcRoute⟩ := hcs
  clear hcRoute
  have q0 : ∀ v, (¬I.ext.fn "Q" [v] = 0 ∨ P.powDefined (I.ext.fn "Q" [v]) (-1)) → ¬I.ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬I.ext.fn "P" [v] = 0 ∧ ¬I.ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0) ∧
        DifferentiableAt 𝕜 (fun v => (I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1, w.1.1.1.2.1, q0 v w.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, I.ext.fnDefined "P" [v] ∧ I.ext.fnDefined "Q" [v] ∧ ¬I.ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1, w.1.1.1.2.1, q0 t w.1.1.1.2.2⟩
  refine fun Φ h1 h2 => ⟨⟨hF.mono fun v w => w.2, ?_⟩, hF.mono fun v w => w.1, ?_⟩
  · filter_upwards [hF, key] with v w z
    exact ⟨⟨hex, z.2⟩, w.1.1.1, .inl z.1⟩
  let u := fun v => I.ext.fn "P" [v] * (I.ext.fn "Q" [v])⁻¹
  have hl := log_pow_stationary_at (c := c) (u := u) K flat
  have hA : HasDerivAt (fun v => Φ "I1" v * I.ln (c * P.pow (u v) n)) _ t :=
    (h1.mul_const (I.ln (c * P.pow (u t) n))).congr_of_eventuallyEq
      (hl.mono fun v hv => by simp only [hv])
  have hJ : HasDerivAt (fun v => -(n * Φ "I2" v)) 0 t := by
    refine (h2.const_mul n).fun_neg.congr_deriv ?_
    rcases flat with hn | ⟨hu, _⟩
    · simp [hn]
    · have hz := hu.deriv
      simp [hz]
  simpa only [add_zero, mul_comm] using hA.fun_add hJ

theorem rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm_holds_complex :
    rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.HoldsForAllExponentsWithHeads rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads, Heads.isPolynomial, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol], fun E hE =>
    rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm_holds_of_laws ((InterpretationLaws.complexWithHeads E).pow)
      (derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) hE)
      (reads_rewrites_complex (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads]) hE)
      (fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm.heads, rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts.heads]) _ rfl [f] [])⟩

/-- With stationary order or quotient, the written logarithm is locally constant. -/
def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm : CalculusRule := { rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction with
  id := "integration.rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm"
  legacyId := some "rubi:3 Logarithms/3.5 Miscellaneous logarithms:5"
  offCutComplex := [.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))]
  conditions := [.pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "P" (.args [(.var "x")]))]) (.args []),
    .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn "Q" (.args [(.var "x")]))]) (.args []),
    .ne (.var "e") (.int 0),
    .or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.body)] }

def rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads : List HeadSemantics := Heads.rewrites :: rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads

theorem rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm_holds_complex :
    rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.HoldsForAllExponentsWithHeads rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence (by decide)
    (by simp [AllHeadsHaveMeaning, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads, Heads.isPolynomial, Heads.derivative, Heads.rewrites, Heads.rewritesSymbol])
    (fun _ _ => branchCutsAreThin_of_moves (by decide)) fun E hE env hcs t hs => ?_
  have K := (InterpretationLaws.complexWithHeads E).pow
  have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads]) hE
  have hpoly : ∀ f, (FieldInterpretation.complex.withHeadInterpretation E).ext.pred ⟨"rubi1", "PolyQ"⟩ [f] [] ↔ Heads.IsPolynomialFunction f :=
    fun f => hE Heads.isPolynomial (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.heads]) _ rfl [f] []
  have hF := hs.mono fun _ h => h.1
  have hR := reads_rewrites_complex (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm.heads]) hE
  have hD : ∀ᶠ v in 𝓝 t, env "d" + env "e" * v ∈ Complex.slitPlane := hs.mono fun v h => by
    have h' := (h.2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm])).2
    simpa [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction,
      evalWithPowers, Function.update] using h'
  have flat : env "p" = 0 ∨
      (HasDerivAt (fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v])⁻¹) 0 t ∧
        ∀ᶠ v in 𝓝 t, (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v])⁻¹ = (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [t] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [t])⁻¹) := by
    have h := hcs (.or (.eq (.var "p") (.int 0)) (rationalLogStationaryChart rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction.body))
      (by simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm])
    exact h.elim (fun h => .inl (by simpa only [evalWithPowers, Int.cast_zero] using h.2.2)) (fun h => .inr (quotient_stationary_at rd hR h hF))
  simp [rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm, rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, eval, evalArguments, Defined, DefinedArguments,
  DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, assignmentWithIntegralValues, K.pow_neg_one, K.pow_two, rd.val, rd.dom, hpoly, -eventually_and, -mul_inv_rev] at hcs hF hD ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨⟨eP, pp, hp⟩, ⟨eQ, pq, hq⟩, e0, hcRoute⟩ := hcs
  clear hcRoute
  have q0 : ∀ v, (¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 ∨ (PowerExtension.complexWithHeads E).powDefined ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v]) (-1)) → ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
    fun v h => h.elim id (K.ne_zero _ _)
  have key : ∀ᶠ v in 𝓝 t, (¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] = 0 ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
      (∀ᶠ v in 𝓝 v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0) ∧
        DifferentiableAt ℂ (fun v => ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v])⁻¹)) v := by
    filter_upwards [hF, eventually_eventually_nhds.2 hF] with v w w'
    have h := K.ne_zero _ _ w.1.1.1.2
    exact ⟨⟨left_ne_zero_of_mul h, q0 v w.1.1.1.1.2.2⟩, w'.mono fun v w => ⟨w.1.1.1.1.1, w.1.1.1.1.2.1, q0 v w.1.1.1.1.2.2⟩,
      Section03_05.differentiableAt_polynomial_quotient (fun v => (hp v).2) (fun v => (hq v).2) (q0 v w.1.1.1.1.2.2)⟩
  have w := hF.self_of_nhds
  have hex : ∃ v, (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "P" [v] ∧ (FieldInterpretation.complex.withHeadInterpretation E).ext.fnDefined "Q" [v] ∧ ¬(FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v] = 0 :=
    ⟨t, w.1.1.1.1.1, w.1.1.1.1.2.1, q0 t w.1.1.1.1.2.2⟩
  have shift : ∀ v, (PowerExtension.complexWithHeads E).powDefined v n → (PowerExtension.complexWithHeads E).powDefined v (n + -1) := fun v h => by
    simpa using K.shift_defined _ _ (-1) h
  have y0 : ∀ v, (¬d + e * v = 0 ∨ (PowerExtension.complexWithHeads E).powDefined (d + e * v) (-1)) → d + e * v ≠ 0 := fun v h => h.elim id (K.ne_zero _ _)
  refine ⟨by
      filter_upwards [hF, key] with v w z
      have h2 := shift _ w.1.2
      have h3 := y0 v w.2
      exact ⟨⟨⟨h3, w.1.1, h2⟩, hex, z.2⟩, w.1.1.1.1, .inl z.1⟩, fun Φ hΦ => ⟨by
      filter_upwards [hF, key] with v w z
      have h3 := y0 v w.2
      exact ⟨⟨h3, w.1⟩, .inl e0⟩, ?_⟩⟩
  let u := fun v => (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "P" [v] * ((FieldInterpretation.complex.withHeadInterpretation E).ext.fn "Q" [v])⁻¹
  have hl := log_pow_stationary_at (c := c) (u := u) K flat
  let L := (PowerExtension.complexWithHeads E).pow (a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln (c * (PowerExtension.complexWithHeads E).pow (u t) p)) n
  have hL : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).pow (a + b * (FieldInterpretation.complex.withHeadInterpretation E).ln (c * (PowerExtension.complexWithHeads E).pow (u v) p)) n = L :=
    hl.mono fun v hv => by rw [hv]
  have hA := ((Complex.hasDerivAt_log hD.self_of_nhds).comp t (((hasDerivAt_id' t).const_mul e).const_add d)).mul_const L
  have hA' : HasDerivAt (fun v => Complex.log (d + e * v) *
      (PowerExtension.complexWithHeads E).pow (a + b *
        (FieldInterpretation.complex.withHeadInterpretation E).ln
          (c * (PowerExtension.complexWithHeads E).pow (u v) p)) n * e⁻¹) _ t :=
    (hA.mul_const e⁻¹).congr_of_eventuallyEq (hL.mono fun v hv => by simp only [hv, Function.comp_apply])
  have hJ : HasDerivAt (fun v => -(b * n * p * e⁻¹ * Φ "I1" v)) 0 t := by
    refine (hΦ.const_mul (b * n * p * e⁻¹)).fun_neg.congr_deriv ?_
    rcases flat with hp | ⟨hu, _⟩
    · simp [hp]
    · have hz := hu.deriv
      simp [hz]
  refine (hA'.fun_add hJ).congr_deriv ?_
  dsimp [L, u]
  simp only [add_zero, mul_one]
  field_simp

private def constantQuotientHeads : HeadInterpretation ℂ :=
  { HeadInterpretation.ofList [(⟨"rubi1", "PolyQ"⟩, Heads.isPolynomialMeaning),
      (⟨"calculus1", "diff"⟩, Heads.derivativeMeaning), (Heads.rewritesSymbol, Heads.rewritesMeaning)] with
    fn := fun _ _ => 1, fnDefined := fun _ _ => True }

private noncomputable def constantQuotientEnv (name : String) : ℂ :=
  if name = "c" then -1 else 1

/-- The four sources admit a nonzero order with constant negative log argument. -/
example :
    let I := FieldInterpretation.complex.withHeadInterpretation constantQuotientHeads
    let P := PowerExtension.complexWithHeads constantQuotientHeads
    ∀ r ∈ [
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm],
      AllConditionsHold I P constantQuotientEnv r.conditions ∧ TermIsDefined I P constantQuotientEnv r.body := by
  have hlog : (1 : ℂ) + Complex.log (-1) ≠ 0 := by
    intro h; simpa [Complex.log_neg_one] using congrArg Complex.re h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl <;>
    norm_num [constantQuotientEnv, constantQuotientHeads,
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReductionAtStationaryLogarithm,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByPartsAtStationaryLogarithm,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReductionAtStationaryLogarithm,
      rubi03_05Rule006PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction,
      rubi03_05Rule008LinearPowerTimesPowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialReduction,
      rubi03_05Rule009LogOfPowerOfQuotientOfPolynomialByPolynomialOverQuadraticBinomialByParts,
      rubi03_05Rule007PowerOfLinearInLogOfPowerOfQuotientOfPolynomialByPolynomialOverLinearReduction,
      AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined, exprValue,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      Expr.args, DefinedSomewhereWithPowers, evalBodiesAsFunctionsWithPowers, evalBodiesAsFunctions,
      evalBodies, Defined, DefinedArguments, DefinedSomewhere, eval, evalArguments, HeadInterpretation.ofList,
      Heads.isPolynomialMeaning, Heads.IsPolynomialFunction, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, rationalLogStationaryChart, rationalLogQuotientExpr,
      lookupMeaning, Heads.rewritesSymbol, Heads.rewritesMeaning, Heads.derivativeMeaning,
      PowerExtension.complexWithHeads, Complex.cpow_natCast, Complex.cpow_one, intValue?_eq_some_iff, hlog]
  all_goals repeat' apply And.intro
  all_goals first
    | exact Or.inr (show ∃ k : ℤ, (1 : ℂ) = ↑k from ⟨1, by simp⟩)
    | exact ⟨(1 : Polynomial ℂ), by simp⟩
    | exact ⟨(0 : ℂ), by norm_num [Complex.slitPlane]⟩

end OSR.Rubi

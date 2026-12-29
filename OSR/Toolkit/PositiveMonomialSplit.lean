module
public import OSR.Toolkit.LocallyConstantScale
import Mathlib.Analysis.SpecialFunctions.Complex.Log

@[expose] public section

/-! A scaled monomial with an arbitrary written split order. -/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- All powers of both bases exist, and the scale separates without a branch change. -/
def ArbitraryMonomialSplit (f x : 𝕜) : Prop :=
  ∀ r : 𝕜, P.powDefined f r ∧ P.powDefined x r ∧ P.powDefined (f * x) r ∧
    P.pow (f * x) r = P.pow f r * P.pow x r

/-- Drop the integer selector on `k(m)` when the source forces a branch-preserving scale. -/
theorem InterpretationLaws.reductionHolds_arbitrary_monomial_split (L : InterpretationLaws I P)
    {cs : List Condition} {F H : Expr} (ts : List (String × Expr))
    (hsubs : allSubstitutionsAreConditions cs ts = true)
    (hF : expressionIsMember (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (factorsOfProductAndQuotient F) = true)
    (hH : samePerm (factorsOfProductAndQuotient H)
      (.pow (.var "x") (.var "m") :: (factorsWithoutExpression
        (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (factorsOfProductAndQuotient F)).map (putVars ts)) = true)
    (hs : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x,
      TermIsDefined I P (Function.update env "x" x) F →
      P.powDefined (env "f" * x) (env "m") → ArbitraryMonomialSplit (P := P) (env "f") x)
    (hkd : ∀ env : String → 𝕜, AllConditionsHold I P env cs → TermIsDefined I P env (.fn "k" (.args [.var "m"])))
    (ha : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x y,
      P.pow (env "f") (x + y) = P.pow (env "f") x * P.pow (env "f") y) :
    ReductionHoldsForAllExponents I P "x" cs F
      (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "f") (.fn "k" (.args [.var "m"])))
        (.pow (.app2 .mul (.var "f") (.var "x")) (fracPart "k" (.var "m"))))
        (.pow (.pow (.var "x") (fracPart "k" (.var "m"))) (.int (-1)))) (.var "I1")) [("I1", H)] := by
  let a : Expr := .pow (.app2 .mul (.var "f") (.var "x")) (.var "m")
  have hF := mem_of_expressionIsMember hF
  refine L.reductionHolds_of_locally_constant_factor_and_quotients [a] [_] _ _
    (perm_cons_factorsWithoutExpression hF) (perm_of_samePerm hH) (by decide) (fun _ h => ⟨h, rfl⟩)
    (fun _ hc t => L.have_same_values_map_substitute_variables hc t hsubs _) ?_
  intro env hc t hFt
  let k := exprValue I P env (.fn "k" (.args [.var "m"]))
  let r := env "m" + -1 * k
  have split : ∀ v, TermIsDefined I P (Function.update env "x" v) F →
      ArbitraryMonomialSplit (P := P) (env "f") v := by
    intro v hv
    apply hs env hc v hv
    have := (factorsOfProductAndQuotient_prod_and_defined _ _).2.1 hv a hF
    simpa [a, TermIsDefined, exprValue, Expr.closed] using this
  let ke : Expr := .fn "k" (.args [.var "m"])
  have hk (v : 𝕜) := L.exprValue_update_of_not_occurs (env := env) (e := ke) v (by decide)
  have rk (v : 𝕜) : exprValue I P (Function.update env "x" v) (fracPart "k" (.var "m")) = r := by
    simpa only [fracPart, exprValue, Function.update_of_ne (by decide : "m" ≠ "x"), Int.cast_neg, Int.cast_one, ke, r, k] using
      congrArg (fun w => env "m" + -1 * w) (hk v).1
  have rd (v : 𝕜) : TermIsDefined I P (Function.update env "x" v) (fracPart "k" (.var "m")) := by
    simpa only [fracPart, TermIsDefined, true_and, ke] using (hk v).2.2 (hkd env hc)
  have eqv : ∀ v, TermIsDefined I P (Function.update env "x" v) F →
      P.pow (env "f") k * P.pow (env "f" * v) r * (P.pow v r)⁻¹ = P.pow (env "f") (env "m") := by
    intro v h
    have hv := split v h
    rw [(hv r).2.2.2, mul_assoc, mul_assoc, mul_inv_cancel₀ (L.alg.ne_zero _ _ (hv r).2.1), mul_one,
      ← ha env hc]
    congr 1
    dsimp [r]
    ring
  have hs0 := split t hFt.self_of_nhds
  have hr0 := L.alg.ne_zero _ _ (hs0 r).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [TermIsDefined, exprValue, Expr.closed] using (hs0 (env "m")).2.1
  · have Hk := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P)
      (ρ := Function.update env "x" t) (a := .var "f") (e := ke) (by decide)
    have Hu := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P)
      (ρ := Function.update env "x" t) (a := .app2 .mul (.var "f") (.var "x")) (e := fracPart "k" (.var "m")) (by decide)
    have Hv := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P)
      (ρ := Function.update env "x" t) (a := .var "x") (e := fracPart "k" (.var "m")) (by decide)
    refine ⟨⟨Hk.1.2 ⟨trivial, (hk t).2.2 (hkd env hc), ?_⟩,
      Hu.1.2 ⟨⟨trivial, trivial⟩, rd t, ?_⟩⟩, termIsDefined_inv.1.2 ⟨Hv.1.2 ⟨trivial, rd t, ?_⟩, ?_⟩⟩
    · rw [(hk t).1]; exact (hs0 k).1
    · rw [rk t]; simpa [exprValue] using (hs0 r).2.2.1
    · rw [rk t]; simpa [exprValue] using (hs0 r).2.1
    · rw [Hv.2, rk t]; simpa [exprValue] using hr0
  · apply (hasDerivAt_const t (P.pow (env "f") (env "m"))).congr_of_eventuallyEq
    filter_upwards [hFt] with v hv
    have hku : evalWithPowers I P (Function.update env "x" v) ke = k := (hk v).1
    simpa only [exprValue, Function.update_of_ne (by decide : "f" ≠ "x"),
      Function.update_self, zpow_neg_one, hku, ke, fracPart, Int.cast_neg, Int.cast_one, r, Function.update_of_ne (by decide : "m" ≠ "x")] using eqv v hv
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hku : evalWithPowers I P (Function.update env "x" t) ke = k := (hk t).1
    simpa only [a, exprValue, Function.update_of_ne (by decide : "f" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_self, zpow_neg_one, hku, ke, fracPart, Int.cast_neg, Int.cast_one, r, Function.update_of_ne (by decide : "m" ≠ "x"),
      (hs0 (env "m")).2.2.2] using congrArg (· * P.pow t (env "m")) (eqv t hFt.self_of_nhds)

end

/-- A positive scale and a positive argument admit an arbitrary real split. -/
theorem arbitraryMonomialSplit_real (E : HeadInterpretation ℝ) {f x : ℝ}
    (hf : 0 < f) (hx : 0 < x) : ArbitraryMonomialSplit (P := PowerExtension.realWithHeads E) f x :=
  fun _ => ⟨.inl hf, .inl hx, .inl (mul_pos hf hx), Real.mul_rpow hf.le hx.le⟩

/-- A positive real scale preserves the complex slit and does not change the principal argument. -/
theorem arbitraryMonomialSplit_complex (E : HeadInterpretation ℂ) {f : ℝ} {x : ℂ}
    (hf : 0 < f) (hx : x ∈ Complex.slitPlane) :
    ArbitraryMonomialSplit (P := PowerExtension.complexWithHeads E) (f : ℂ) x := by
  have hfx : (f : ℂ) * x ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff] at hx ⊢
    simpa only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] using
      hx.imp (mul_pos hf ·) (mul_ne_zero hf.ne' ·)
  intro r
  refine ⟨.inl (Complex.ofReal_mem_slitPlane.2 hf), .inl hx, .inl hfx, ?_⟩
  change ((f : ℂ) * x) ^ r = (f : ℂ) ^ r * x ^ r
  exact Complex.mul_cpow (by simpa only [Complex.arg_ofReal_of_nonneg hf.le, zero_add] using
    ⟨Complex.neg_pi_lt_arg x, Complex.arg_le_pi x⟩) r

end OSR.Toolkit

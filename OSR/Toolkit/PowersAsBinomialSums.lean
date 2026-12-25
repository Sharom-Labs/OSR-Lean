module

public import OSR.Heads.BinomialSum
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rules that multiply out powers of a sum whose terms have any exponents

`∫ (c x)^m (a + b x^n)^p dx = ∫ (c x)^m osr1#binomial_sum[a, b x^n, p] dx` for a natural number `p`
and every `m` and `n`.  `OSR/Toolkit/BinomialExpansion.lean` writes the sum out, but only for terms
with numerals as exponents.

* `Expr.withBinomialSums cs`: the integrand with `osr1#binomial_sum[u, w, p]` in place of each
  factor `(u + w)^p` for which the conditions `cs` say that `p` is a natural number;
* `binomialSum_read`: `osr1#binomial_sum[u, w, p]` is defined and has the value `(u + w)^p`;
* `IsBinomialSumRewriting r`: the rule `r` has the form above;
* `holdsForAllExponentsWithHeads_real_of_binomialSum`, `holdsForAllExponentsWithHeads_complex_of_binomialSum`: `r` holds.
-/

namespace OSR

/-- `osr1#binomial_sum[u, w, p]`. -/
def Expr.binomialSum (u w p : Expr) : Expr :=
  .head ⟨"osr1", "binomial_sum"⟩ (.cons u (.cons w (.cons p .nil)))

/-- `osr1#binomial_sum[u, w, p]` for `(u + w)^p` if `cs` say that `p` is a natural number. -/
def Expr.powerAsBinomialSum (cs : List Condition) : Expr → Expr
  | .pow (.app2 .add u w) (.var p) =>
    if Toolkit.naturalExponent cs p = true then .binomialSum u w (.var p)
    else .pow (.app2 .add u w) (.var p)
  | e => e

/-- `Expr.powerAsBinomialSum` in each factor of a product. -/
def Expr.withBinomialSums (cs : List Condition) : Expr → Expr
  | .app2 .mul a b => .app2 .mul (a.withBinomialSums cs) (b.withBinomialSums cs)
  | e => e.powerAsBinomialSum cs

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- **`osr1#binomial_sum[u, w, p]` is `(u + w)^p`** for a natural number `p`, wherever `u` and `w`
have values. -/
theorem binomialSum_read (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning)
    {ρ : String → 𝕜} {u w p : Expr} {N : ℕ} (hp : DefinedWithPowers I P ρ p) (hN : evalWithPowers I P ρ p = N)
    (hu : DefinedWithPowers I P ρ u) (hw : DefinedWithPowers I P ρ w) :
    DefinedWithPowers I P ρ (.binomialSum u w p) ∧
      evalWithPowers I P ρ (.binomialSum u w p) = (evalWithPowers I P ρ u + evalWithPowers I P ρ w) ^ N := by
  have h := hB [evalWithPowers I P ρ u, evalWithPowers I P ρ w, evalWithPowers I P ρ p]
  refine ⟨⟨⟨hu, hw, hp, trivial⟩, h.2.2 ⟨N, hN.symm⟩⟩, h.1.trans ?_⟩
  change binomialSumValue (evalWithPowers I P ρ u) (evalWithPowers I P ρ w) (evalWithPowers I P ρ p) = _
  rw [hN, binomial_sum_value_natCast]

theorem power_as_binomial_sum_read (K : PowerDerivativeLaws I P)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) {cs : List Condition} {ρ : String → 𝕜}
    (hρ : ∀ p, naturalExponent cs p = true → ∃ N : ℕ, ρ p = N) (e : Expr) :
    DefinedWithPowers I P ρ e → DefinedWithPowers I P ρ (e.powerAsBinomialSum cs) ∧
      evalWithPowers I P ρ (e.powerAsBinomialSum cs) = evalWithPowers I P ρ e := by
  unfold Expr.powerAsBinomialSum
  split
  · rename_i u w p
    split
    · rename_i hp
      intro hd
      obtain ⟨N, hN⟩ := hρ p hp
      obtain ⟨h₁, h₂⟩ := binomialSum_read (P := P) hB (p := .var p) trivial hN hd.1.1 hd.1.2
      refine ⟨h₁, h₂.trans ?_⟩
      simp only [evalWithPowers, hN]
      rw [← Int.cast_natCast, K.pow_int, zpow_natCast]
    · exact fun hd => ⟨hd, rfl⟩
  · exact fun hd => ⟨hd, rfl⟩

theorem with_binomial_sums_read (K : PowerDerivativeLaws I P)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) {cs : List Condition} {ρ : String → 𝕜}
    (hρ : ∀ p, naturalExponent cs p = true → ∃ N : ℕ, ρ p = N) (e : Expr)
    (hd : DefinedWithPowers I P ρ e) :
    DefinedWithPowers I P ρ (e.withBinomialSums cs) ∧
      evalWithPowers I P ρ (e.withBinomialSums cs) = evalWithPowers I P ρ e := by
  induction e with
  | app2 o a b iha ihb =>
    cases o with
    | mul =>
      obtain ⟨h₁, h₂⟩ := iha hd.1
      obtain ⟨h₃, h₄⟩ := ihb hd.2
      exact ⟨⟨h₁, h₃⟩, congrArg₂ (· * ·) h₂ h₄⟩
    | _ => exact power_as_binomial_sum_read K hB hρ _ hd
  | _ => exact power_as_binomial_sum_read K hB hρ _ hd

/-! ### Rules -/

section Rules

variable {r : CalculusRule}

/-- The rule `r` is `∫ F dx = ∫ H dx`, where `H` has `osr1#binomial_sum[u, w, p]` in place of each
factor `(u + w)^p` of `F` whose exponent is a natural number by the conditions of `r`. -/
structure IsBinomialSumRewriting (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", r.body.withBinomialSums r.conditions)] := by decide
  exponent : naturalExponent r.conditions "x" = false := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_binomialSum (L : PolynomialLawsNearPoint I P)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) (hr : IsBinomialSumRewriting r) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1")
      [("I1", r.body.withBinomialSums r.conditions)] := by
    refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd =>
      with_binomial_sums_read L.pow hB (fun p hp => ?_) _ hd
    have hx : p ≠ "x" := by
      rintro rfl
      exact Bool.false_ne_true (hr.exponent.symm.trans hp)
    obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hp
    exact ⟨N, (Function.update_of_ne hx _ _).trans hN⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

/-- **A rule that writes powers of sums as `osr1#binomial_sum` holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_binomialSum (hr : IsBinomialSumRewriting r) :
    r.HoldsForAllExponentsWithHeads [Heads.binomialSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.binomialSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_binomialSum (PolynomialLawsNearPoint.realWithHeads E) (hE Heads.binomialSum (by simp) _ rfl) hr

/-- **A rule that writes powers of sums as `osr1#binomial_sum` holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_binomialSum (hr : IsBinomialSumRewriting r) :
    r.HoldsForAllExponentsWithHeads [Heads.binomialSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.binomialSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_binomialSum (PolynomialLawsNearPoint.complexWithHeads E)
    (hE Heads.binomialSum (by simp) _ rfl) hr

end Rules

end OSR.Toolkit

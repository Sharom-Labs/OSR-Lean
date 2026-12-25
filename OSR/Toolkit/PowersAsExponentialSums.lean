module

public import OSR.Heads.ImaginaryUnit
public import OSR.Toolkit.PowersAsBinomialSums

@[expose] public section

/-!
# Rules that write powers of trigonometric functions as sums of exponentials

RUBI's `∫ F^u sin(v)^n dx = ∫ ExpandTrigToExp[F^u, sin(v)^n] dx` for a natural number `n`.  The
expansion is the binomial theorem for the two exponentials of `sin v`:
`osr1#binomial_sum[i/2 exp(-i v), -i/2 exp(i v), n]`.

* `trigonometricExponentials`, `hyperbolicExponentials`: the two terms of `sin z`, `cos z`,
  `sinh z`, and `cosh z`;
* `Expr.withExponentialSums`: the integrand with a sum in place of each power of such a function
  whose exponent is a natural number by the conditions;
* `IsExponentialSumRewriting`: the rule has the form above;
* `holdsForAllExponentsWithHeads_complex_of_trigonometric_exponentials`: over ℂ, because the sum has `i`;
* `holdsForAllExponentsWithHeads_real_of_hyperbolic_exponentials`, `holdsForAllExponentsWithHeads_complex_of_hyperbolic_exponentials`.
-/

namespace OSR

/-- The two terms of `sin z` and `cos z` as sums of exponentials. -/
def Expr.trigonometricExponentials : UnaryOperation → Expr → Option (Expr × Expr)
  | .sin, z => some
    (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ .nil) (.pow (.int 2) (.int (-1))))
      (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ .nil)) z)),
     .app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ .nil))
      (.pow (.int 2) (.int (-1)))) (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ .nil) z)))
  | .cos, z => some
    (.app2 .mul (.pow (.int 2) (.int (-1)))
      (.app1 .exp (.app2 .mul (.head ⟨"nums1", "i"⟩ .nil) z)),
     .app2 .mul (.pow (.int 2) (.int (-1)))
      (.app1 .exp (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ .nil)) z)))
  | _, _ => none

/-- The two terms of `sinh z` and `cosh z` as sums of exponentials. -/
def Expr.hyperbolicExponentials : UnaryOperation → Expr → Option (Expr × Expr)
  | .sinh, z => some
    (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp z),
     .app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))
      (.app1 .exp (.app2 .mul (.int (-1)) z)))
  | .cosh, z => some
    (.app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp z),
     .app2 .mul (.pow (.int 2) (.int (-1))) (.app1 .exp (.app2 .mul (.int (-1)) z)))
  | _, _ => none

/-- `osr1#binomial_sum[s, t, p]` for `f(z)^p` if `f(z)` has the terms `s` and `t` and the conditions
`cs` say that `p` is a natural number. -/
def Expr.powerAsExponentialSum (terms : UnaryOperation → Expr → Option (Expr × Expr)) (cs : List Condition) :
    Expr → Expr
  | .pow (.app1 o z) (.var p) =>
    match Toolkit.naturalExponent cs p, terms o z with
    | true, some (s, t) => .binomialSum s t (.var p)
    | _, _ => .pow (.app1 o z) (.var p)
  | e => e

/-- `Expr.powerAsExponentialSum` in each factor of a product. -/
def Expr.withExponentialSums (terms : UnaryOperation → Expr → Option (Expr × Expr)) (cs : List Condition) :
    Expr → Expr
  | .app2 .mul a b => .app2 .mul (a.withExponentialSums terms cs) (b.withExponentialSums terms cs)
  | e => e.powerAsExponentialSum terms cs

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

section General

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {terms : UnaryOperation → Expr → Option (Expr × Expr)}

/-- Where `f(z)` is defined, so are its two terms, and `f(z)` is their sum. -/
def ReadsTerms (I : FieldInterpretation 𝕜) (P : PowerExtension I)
    (terms : UnaryOperation → Expr → Option (Expr × Expr)) : Prop :=
  ∀ (ρ : String → 𝕜) (o : UnaryOperation) (z s t : Expr), terms o z = some (s, t) →
    DefinedWithPowers I P ρ (.app1 o z) → DefinedWithPowers I P ρ s ∧ DefinedWithPowers I P ρ t ∧
      evalWithPowers I P ρ s + evalWithPowers I P ρ t = evalWithPowers I P ρ (.app1 o z)

theorem power_as_exponential_sum_read (K : PowerDerivativeLaws I P) (hT : ReadsTerms I P terms)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) {cs : List Condition} {ρ : String → 𝕜}
    (hρ : ∀ p, naturalExponent cs p = true → ∃ N : ℕ, ρ p = N) (e : Expr) :
    DefinedWithPowers I P ρ e → DefinedWithPowers I P ρ (e.powerAsExponentialSum terms cs) ∧
      evalWithPowers I P ρ (e.powerAsExponentialSum terms cs) = evalWithPowers I P ρ e := by
  unfold Expr.powerAsExponentialSum
  split
  · rename_i o z p
    split
    · rename_i s t hp hz
      intro hd
      obtain ⟨N, hN⟩ := hρ p hp
      obtain ⟨h₁, h₂, h₃⟩ := hT ρ o z s t hz hd.1
      obtain ⟨h₄, h₅⟩ := binomialSum_read (P := P) hB (p := .var p) trivial hN h₁ h₂
      refine ⟨h₄, h₅.trans ?_⟩
      change _ = P.pow (evalWithPowers I P ρ (.app1 o z)) (ρ p)
      rw [h₃, hN, ← Int.cast_natCast, K.pow_int, zpow_natCast]
    · exact fun hd => ⟨hd, rfl⟩
  · exact fun hd => ⟨hd, rfl⟩

theorem with_exponential_sums_read (K : PowerDerivativeLaws I P) (hT : ReadsTerms I P terms)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning) {cs : List Condition} {ρ : String → 𝕜}
    (hρ : ∀ p, naturalExponent cs p = true → ∃ N : ℕ, ρ p = N) (e : Expr)
    (hd : DefinedWithPowers I P ρ e) :
    DefinedWithPowers I P ρ (e.withExponentialSums terms cs) ∧
      evalWithPowers I P ρ (e.withExponentialSums terms cs) = evalWithPowers I P ρ e := by
  induction e with
  | app2 o a b iha ihb =>
    cases o with
    | mul =>
      obtain ⟨h₁, h₂⟩ := iha hd.1
      obtain ⟨h₃, h₄⟩ := ihb hd.2
      exact ⟨⟨h₁, h₃⟩, congrArg₂ (· * ·) h₂ h₄⟩
    | _ => exact power_as_exponential_sum_read K hT hB hρ _ hd
  | _ => exact power_as_exponential_sum_read K hT hB hρ _ hd

/-- The rule `r` is `∫ F dx = ∫ H dx`, where `H` has a sum of exponentials in place of each power
`f(z)^p` of `F` whose exponent is a natural number by the conditions of `r`. -/
structure IsExponentialSumRewriting (terms : UnaryOperation → Expr → Option (Expr × Expr)) (r : CalculusRule) :
    Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", r.body.withExponentialSums terms r.conditions)] := by decide
  exponent : naturalExponent r.conditions "x" = false := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_exponential_sum {r : CalculusRule} (L : PolynomialLawsNearPoint I P) (hT : ReadsTerms I P terms)
    (hB : I.ext.GivesMeaning Heads.binomialSum.sym binomialSumMeaning)
    (hr : IsExponentialSumRewriting terms r) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1")
      [("I1", r.body.withExponentialSums terms r.conditions)] := by
    refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd =>
      with_exponential_sums_read L.pow hT hB (fun p hp => ?_) _ hd
    have hx : p ≠ "x" := by
      rintro rfl
      exact Bool.false_ne_true (hr.exponent.symm.trans hp)
    obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hp
    exact ⟨N, (Function.update_of_ne hx _ _).trans hN⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

/-- `1/2`, as the statements write it. -/
theorem half_read (K : PowerDerivativeLaws I P) (ρ : String → 𝕜) :
    DefinedWithPowers I P ρ (.pow (.int 2) (.int (-1))) ∧
      evalWithPowers I P ρ (.pow (.int 2) (.int (-1))) = 2⁻¹ := by
  have h : evalWithPowers I P ρ (.pow (.int 2) (.int (-1))) = 2⁻¹ := by
    change P.pow ((2 : ℤ) : 𝕜) ((-1 : ℤ) : 𝕜) = 2⁻¹
    rw [K.pow_int, zpow_neg_one, Int.cast_ofNat]
  exact ⟨⟨trivial, trivial, .inl ⟨rfl, -1, I.toInt?_cast (-1), fun _ =>
    Int.cast_ne_zero.2 (by decide)⟩⟩, h⟩

/-- `-1`, as the statements write it. -/
theorem minus_one_read (ρ : String → 𝕜) : evalWithPowers I P ρ (.int (-1)) = -1 := by
  change ((-1 : ℤ) : 𝕜) = -1
  push_cast
  rfl

end General

/-! ### Trigonometric functions -/

theorem reads_terms_trigonometric {E : HeadInterpretation ℂ}
    (hi : E.head ⟨"nums1", "i"⟩ [] = Complex.I ∧ E.headDefined ⟨"nums1", "i"⟩ []) :
    ReadsTerms (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      Expr.trigonometricExponentials := by
  intro ρ o z s t h hd
  obtain ⟨h₁, h₂⟩ := half_read (PolynomialLawsNearPoint.complexWithHeads E).pow ρ
  have h₃ := minus_one_read (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) ρ
  have h₄ : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ
      (.head ⟨"nums1", "i"⟩ .nil) := ⟨trivial, hi.2⟩
  have h₅ : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ
      (.head ⟨"nums1", "i"⟩ .nil) = Complex.I := hi.1
  cases o with
  | sin =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨⟨h₄, h₁⟩, ⟨trivial, h₄⟩, hd⟩, ⟨⟨⟨trivial, h₄⟩, h₁⟩, h₄, hd⟩, ?_⟩
    change evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) * evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) *
          evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) *
        evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) * evalWithPowers _ _ ρ z) =
      Complex.sin (evalWithPowers _ _ ρ z)
    have e₁ : -1 * Complex.I * evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z =
        -evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z * Complex.I := by ring
    have e₂ : Complex.I * evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z =
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z * Complex.I := by ring
    rw [h₂, h₃, h₅, Complex.sin, e₁, e₂]
    ring
  | cos =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨h₁, h₄, hd⟩, ⟨h₁, ⟨trivial, h₄⟩, hd⟩, ?_⟩
    change evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) * evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ (.head ⟨"nums1", "i"⟩ .nil) *
          evalWithPowers _ _ ρ z) =
      Complex.cos (evalWithPowers _ _ ρ z)
    have e₁ : -1 * Complex.I * evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z =
        -evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z * Complex.I := by ring
    have e₂ : Complex.I * evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z =
        evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) ρ z * Complex.I := by ring
    rw [h₂, h₃, h₅, Complex.cos, e₁, e₂]
    ring
  | _ => exact absurd h (by simp [Expr.trigonometricExponentials])

/-- **A rule that writes powers of `sin` and `cos` as sums of exponentials holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_trigonometric_exponentials {r : CalculusRule}
    (hr : IsExponentialSumRewriting Expr.trigonometricExponentials r) :
    r.HoldsForAllExponentsWithHeads [Heads.imaginaryUnit, Heads.binomialSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.imaginaryUnit, Heads.binomialSum], fun E hE => ?_⟩
  have hi := hE Heads.imaginaryUnit (by simp) _ rfl []
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_exponential_sum (PolynomialLawsNearPoint.complexWithHeads E)
    (reads_terms_trigonometric ⟨hi.1, hi.2.2 rfl⟩) (hE Heads.binomialSum (by simp) _ rfl) hr

/-! ### Hyperbolic functions -/

theorem reads_terms_hyperbolic_real (E : HeadInterpretation ℝ) :
    ReadsTerms (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) Expr.hyperbolicExponentials := by
  intro ρ o z s t h hd
  obtain ⟨h₁, h₂⟩ := half_read (PolynomialLawsNearPoint.realWithHeads E).pow ρ
  have h₃ := minus_one_read (I := FieldInterpretation.real.withHeadInterpretation E) (P := PowerExtension.realWithHeads E) ρ
  cases o with
  | sinh =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨h₁, hd.1⟩, ⟨⟨trivial, h₁⟩, trivial, hd.1⟩, ?_⟩
    change evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) * Real.exp (evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Real.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ z) = Real.sinh (evalWithPowers _ _ ρ z)
    rw [h₂, h₃, Real.sinh_eq, neg_one_mul (evalWithPowers _ _ ρ z)]
    ring
  | cosh =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨h₁, hd.1⟩, ⟨h₁, trivial, hd.1⟩, ?_⟩
    change evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) * Real.exp (evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Real.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ z) = Real.cosh (evalWithPowers _ _ ρ z)
    rw [h₂, h₃, Real.cosh_eq, neg_one_mul (evalWithPowers _ _ ρ z)]
    ring
  | _ => exact absurd h (by simp [Expr.hyperbolicExponentials])

theorem reads_terms_hyperbolic_complex (E : HeadInterpretation ℂ) :
    ReadsTerms (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      Expr.hyperbolicExponentials := by
  intro ρ o z s t h hd
  obtain ⟨h₁, h₂⟩ := half_read (PolynomialLawsNearPoint.complexWithHeads E).pow ρ
  have h₃ := minus_one_read (I := FieldInterpretation.complex.withHeadInterpretation E) (P := PowerExtension.complexWithHeads E) ρ
  cases o with
  | sinh =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨h₁, hd.1⟩, ⟨⟨trivial, h₁⟩, trivial, hd.1⟩, ?_⟩
    change evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) * Complex.exp (evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ z) = Complex.sinh (evalWithPowers _ _ ρ z)
    rw [h₂, h₃, Complex.sinh, neg_one_mul (evalWithPowers _ _ ρ z)]
    ring
  | cosh =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨⟨h₁, hd.1⟩, ⟨h₁, trivial, hd.1⟩, ?_⟩
    change evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) * Complex.exp (evalWithPowers _ _ ρ z) +
      evalWithPowers _ _ ρ (.pow (.int 2) (.int (-1))) *
        Complex.exp (evalWithPowers _ _ ρ (.int (-1)) * evalWithPowers _ _ ρ z) = Complex.cosh (evalWithPowers _ _ ρ z)
    rw [h₂, h₃, Complex.cosh, neg_one_mul (evalWithPowers _ _ ρ z)]
    ring
  | _ => exact absurd h (by simp [Expr.hyperbolicExponentials])

/-- **A rule that writes powers of `sinh` and `cosh` as sums of exponentials holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_hyperbolic_exponentials {r : CalculusRule}
    (hr : IsExponentialSumRewriting Expr.hyperbolicExponentials r) :
    r.HoldsForAllExponentsWithHeads [Heads.binomialSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.binomialSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_exponential_sum (PolynomialLawsNearPoint.realWithHeads E) (reads_terms_hyperbolic_real E)
    (hE Heads.binomialSum (by simp) _ rfl) hr

/-- **A rule that writes powers of `sinh` and `cosh` as sums of exponentials holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_hyperbolic_exponentials {r : CalculusRule}
    (hr : IsExponentialSumRewriting Expr.hyperbolicExponentials r) :
    r.HoldsForAllExponentsWithHeads [Heads.binomialSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.binomialSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_exponential_sum (PolynomialLawsNearPoint.complexWithHeads E) (reads_terms_hyperbolic_complex E)
    (hE Heads.binomialSum (by simp) _ rfl) hr

end OSR.Toolkit

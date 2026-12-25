module

public import OSR.FractionalPower.WithExt
public import OSR.Toolkit.ExpandedFactors

@[expose] public section

/-!
# Partial fractions for two different linear factors

If `b c - a d ≠ 0`, then `1/((a + b x) (c + d x))` is
`b/(b c - a d) 1/(a + b x) - d/(b c - a d) 1/(c + d x)`.

* `inverse_read`, `ne_zero_of_inverse_defined`: `e^(-1)`, as the statements write it;
* `IsTwoLinearFactors r`: the rule `r` is `∫ (e + f x)^p/((a + b x) (c + d x)) dx`, with the partial
  fractions in the integral;
* `holdsForAllExponentsWithHeads_real_of_two_linear_factors`, `holdsForAllExponentsWithHeads_complex_of_two_linear_factors`: `r` holds.
-/

namespace OSR

/-- `(e + f x)^p`. -/
def Expr.linearPower : Expr :=
  .pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "p")

/-- `a + b x`, for two names `a` and `b`. -/
def Expr.linearFactor (a b : String) : Expr :=
  .app2 .add (.var a) (.app2 .mul (.var b) (.var "x"))

/-- `b c - a d`. -/
def Expr.linearFactorsDeterminant : Expr :=
  .app2 .add (.app2 .mul (.var "b") (.var "c"))
    (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))

/-- `b (b c - a d)^(-1) (a + b x)^(-1) + (-1) d (b c - a d)^(-1) (c + d x)^(-1)`. -/
def Expr.twoLinearFactorsPartialFractions : Expr :=
  .app2 .add
    (.app2 .mul (.app2 .mul (.var "b") (.pow .linearFactorsDeterminant (.int (-1))))
      (.pow (.linearFactor "a" "b") (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.pow .linearFactorsDeterminant (.int (-1)))) (.pow (.linearFactor "c" "d") (.int (-1))))

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `e^(-1)` is defined where `e` is defined and not 0, and it is the reciprocal of `e`. -/
theorem inverse_read (K : PowerDerivativeLaws I P) {ρ : String → 𝕜} {e : Expr} (hd : DefinedWithPowers I P ρ e)
    (h : evalWithPowers I P ρ e ≠ 0) : DefinedWithPowers I P ρ (.pow e (.int (-1))) ∧
      evalWithPowers I P ρ (.pow e (.int (-1))) = (evalWithPowers I P ρ e)⁻¹ :=
  ⟨⟨hd, trivial, .inl ⟨rfl, -1, I.toInt?_cast (-1), fun _ => h⟩⟩, by
    change P.pow (evalWithPowers I P ρ e) ((-1 : ℤ) : 𝕜) = _
    rw [K.pow_int, zpow_neg_one]⟩

/-- Where `e^(-1)` is defined, `e` is not 0. -/
theorem ne_zero_of_inverse_defined (K : PowerDerivativeLaws I P) {ρ : String → 𝕜} {e : Expr}
    (h : DefinedWithPowers I P ρ (.pow e (.int (-1)))) : evalWithPowers I P ρ e ≠ 0 := by
  rcases h.2.2 with ⟨-, n, hn, h₁⟩ | h₁
  · have hn' : some (-1 : ℤ) = some n := (I.toInt?_cast (-1)).symm.trans hn
    have hn₁ := Option.some.inj hn'
    exact h₁ (by omega)
  · exact K.ne_zero _ _ h₁

/-- The rule `r` is `∫ (e + f x)^p/((a + b x) (c + d x)) dx`, with the partial fractions of
`1/((a + b x) (c + d x))` in the integral and the condition `b c - a d ≠ 0`. -/
structure IsTwoLinearFactors (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  body : r.body = .app2 .mul .linearPower
    (.pow (.app2 .mul (.linearFactor "a" "b") (.linearFactor "c" "d")) (.int (-1))) := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals =
    [("I1", .app2 .mul .linearPower .twoLinearFactorsPartialFractions)] := by rfl
  conditions : r.conditions = [.ne .linearFactorsDeterminant (.int 0)] := by rfl
  excluded : r.excluded = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_two_linear_factors (K : PowerDerivativeLaws I P) {r : CalculusRule}
    (hr : IsTwoLinearFactors r) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" [.ne .linearFactorsDeterminant (.int 0)]
      (.app2 .mul .linearPower
        (.pow (.app2 .mul (.linearFactor "a" "b") (.linearFactor "c" "d")) (.int (-1))))
      (.var "I1") [("I1", .app2 .mul .linearPower .twoLinearFactorsPartialFractions)] := by
    refine reductionHoldsForAllExponents_of_same_value (by decide) fun env hc t hd => ?_
    have h₁ := ne_zero_of_inverse_defined K hd.2
    have h₂ : evalWithPowers I P (Function.update env "x" t) (.linearFactor "a" "b") ≠ 0 :=
      left_ne_zero_of_mul h₁
    have h₃ : evalWithPowers I P (Function.update env "x" t) (.linearFactor "c" "d") ≠ 0 :=
      right_ne_zero_of_mul h₁
    have h₄ : evalWithPowers I P (Function.update env "x" t) .linearFactorsDeterminant ≠ 0 := by
      have h₅ := (hc _ List.mem_cons_self).2.2
      simpa [Expr.linearFactorsDeterminant, evalWithPowers] using h₅
    obtain ⟨d₁, e₁⟩ := inverse_read K (ρ := Function.update env "x" t)
      (e := .app2 .mul (.linearFactor "a" "b") (.linearFactor "c" "d")) hd.2.1 h₁
    obtain ⟨d₂, e₂⟩ := inverse_read K hd.2.1.1 h₂
    obtain ⟨d₃, e₃⟩ := inverse_read K hd.2.1.2 h₃
    obtain ⟨d₄, e₄⟩ := inverse_read K (ρ := Function.update env "x" t)
      (e := .linearFactorsDeterminant)
      ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, trivial⟩ h₄
    refine ⟨⟨hd.1, ⟨⟨trivial, d₄⟩, d₂⟩, ⟨⟨trivial, trivial⟩, d₄⟩, d₃⟩, ?_⟩
    change evalWithPowers I P _ .linearPower *
        (evalWithPowers I P _ (.var "b") * evalWithPowers I P _ (.pow .linearFactorsDeterminant (.int (-1))) *
          evalWithPowers I P _ (.pow (.linearFactor "a" "b") (.int (-1))) +
        evalWithPowers I P _ (.int (-1)) * evalWithPowers I P _ (.var "d") *
          evalWithPowers I P _ (.pow .linearFactorsDeterminant (.int (-1))) *
          evalWithPowers I P _ (.pow (.linearFactor "c" "d") (.int (-1)))) =
      evalWithPowers I P _ .linearPower * evalWithPowers I P _
        (.pow (.app2 .mul (.linearFactor "a" "b") (.linearFactor "c" "d")) (.int (-1)))
    rw [e₁, e₂, e₃, e₄]
    congr 1
    have e₅ : evalWithPowers I P (Function.update env "x" t) (.app2 .mul (.linearFactor "a" "b")
        (.linearFactor "c" "d")) = evalWithPowers I P (Function.update env "x" t) (.linearFactor "a" "b") *
          evalWithPowers I P (Function.update env "x" t) (.linearFactor "c" "d") := rfl
    rw [e₅]
    have e₆ : evalWithPowers I P (Function.update env "x" t) .linearFactorsDeterminant =
        evalWithPowers I P (Function.update env "x" t) (.var "b") *
          evalWithPowers I P (Function.update env "x" t) (.linearFactor "c" "d") -
        evalWithPowers I P (Function.update env "x" t) (.var "d") *
          evalWithPowers I P (Function.update env "x" t) (.linearFactor "a" "b") := by
      simp only [Expr.linearFactorsDeterminant, Expr.linearFactor, evalWithPowers]
      push_cast
      ring
    have e₇ : evalWithPowers I P (Function.update env "x" t) (.int (-1)) = -1 := by
      simp only [evalWithPowers]
      push_cast
      rfl
    rw [e₇]
    rw [e₆] at h₄ ⊢
    field_simp
    ring
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals, hr.conditions, hr.body]
  exact h

theorem holdsForAllExponentsWithHeads_real_of_two_linear_factors {r : CalculusRule} (hr : IsTwoLinearFactors r)
    (h : r.offCutReal = [] := by rfl) : r.HoldsForAllExponentsWithHeads [] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  rw [h]
  exact holdsAwayFromExcludedPointsWithPowers_of_two_linear_factors (PowerDerivativeLaws.realWithHeads E) hr

theorem holdsForAllExponentsWithHeads_complex_of_two_linear_factors {r : CalculusRule} (hr : IsTwoLinearFactors r)
    (h : r.offCutComplex = [] := by rfl) : r.HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  rw [h]
  exact holdsAwayFromExcludedPointsWithPowers_of_two_linear_factors (PowerDerivativeLaws.complexWithHeads E) hr

end OSR.Toolkit

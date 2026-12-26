module

public import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ConstantFactor

@[expose] public section
noncomputable section

/-! # Constant scaling of a binomial power -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem normalized_power (L : InterpretationLaws I P)
    (positive : ∀ a z p, I.lt 0 a → P.powDefined (a * z) p →
      P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p)
    {a z p : 𝕜} (ha : a ≠ 0) (h : (∃ k : ℤ, p = k) ∨ I.lt 0 a)
    (hp : P.powDefined (a * z) p) :
    P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p := by
  rcases h with ⟨k, rfl⟩ | h
  · exact ⟨L.pow.int_defined _ _ ha, L.pow.int_defined _ _ (right_ne_zero_of_mul (L.pow.ne_zero _ _ hp)),
      by simp only [L.pow.pow_int, mul_zpow]⟩
  · exact positive _ _ _ h hp

local notation "cs" => [Condition.ne (Expr.var "a") (Expr.int 0),
  Condition.or (Condition.int (Expr.var "p")) (Condition.gt (Expr.var "a") (Expr.int 0))]
local notation "U₀" => Expr.app2 OSR.BinaryOperation.add (Expr.var "a")
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n")))
local notation "V₀" => Expr.app2 OSR.BinaryOperation.add (Expr.int 1) (Expr.app2 OSR.BinaryOperation.mul
  (Expr.app2 OSR.BinaryOperation.mul (Expr.var "b") (Expr.pow (Expr.var "x") (Expr.var "n")))
  (Expr.pow (Expr.var "a") (Expr.int (-1))))

/-- Keep the other factor on its original side of the binomial. -/
def normalizedBinomialProduct (left : Bool) (base weight : Expr) : Expr :=
  if left then .app2 .mul (.pow base (.var "p")) weight else .app2 .mul weight (.pow base (.var "p"))

/-- The same normalization works with any unchanged weight and in either factor order. -/
theorem normalized_binomial_constant_scale_holds (L : InterpretationLaws I P)
    (positive : ∀ a z p, I.lt 0 a → P.powDefined (a * z) p →
      P.powDefined a p ∧ P.powDefined z p ∧ P.pow (a * z) p = P.pow a p * P.pow z p)
    (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents I P "x" cs (normalizedBinomialProduct left U₀ W)
      (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")) [("I1", normalizedBinomialProduct left V₀ W)] := by
  refine L.reduction_holds_of_constant_quotient (by decide) (fun env hc x hx => ?_) (fun env _ x y _ _ => ?_)
  · let ρ := Function.update env "x" x
    have hw : TermIsDefined I P ρ W := by
      cases left with
      | false => exact hx.1
      | true => exact hx.2
    have hU : TermIsDefined I P ρ (Expr.pow U₀ (Expr.var "p")) := by
      cases left with
      | false => exact hx.2
      | true => exact hx.1
    simp only [AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, Expr.closed, String.reduceEq,
      ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, true_and, and_true,
      ite_true, ite_false, Bool.false_eq_true, false_and, false_or, Int.cast_zero] at hc hU
    obtain ⟨ha, hh⟩ := hc
    have eq : env "a" * (1 + env "b" * P.pow x (env "n") * (env "a")⁻¹) =
        env "a" + env "b" * P.pow x (env "n") := by field_simp
    obtain ⟨hA, hN, hprod⟩ := normalized_power L positive ha hh
      (z := 1 + env "b" * P.pow x (env "n") * (env "a")⁻¹) (eq.symm ▸ hU.2)
    rw [eq] at hprod
    have hV : TermIsDefined I P ρ (Expr.pow V₀ (Expr.var "p")) := by
      simp only [ρ, TermIsDefined, exprValue, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
        Function.update_of_ne, Function.update_self, true_and, and_true, ite_true, ite_false,
        Bool.false_eq_true, false_and, false_or, Int.cast_one, Int.cast_neg, zpow_neg_one]
      exact ⟨⟨hU.1, fun _ => ha⟩, hN⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [AllIntegrandsDefined, List.mem_singleton, forall_eq]
      cases left with
      | false => exact ⟨⟨hw, hV⟩, trivial⟩
      | true => exact ⟨⟨hV, hw⟩, trivial⟩
    · exact ⟨trivial, trivial, Or.inr hA⟩
    · cases left <;>
        simp only [normalizedBinomialProduct, Bool.false_eq_true, ite_false, ite_true,
          exprValue, Expr.closed,
          Function.update_of_ne, Function.update_self, String.reduceEq, ne_eq, not_false_eq_true,
          ite_true, ite_false, Int.cast_one, Int.cast_neg, zpow_neg_one, hprod] <;> ring
  · simp [exprValue, Expr.closed]

private theorem real_positive_scale (a z p : ℝ) (ha : FieldInterpretation.real.lt 0 a)
    (h : PowerExtension.real.powDefined (a * z) p) :
    PowerExtension.real.powDefined a p ∧ PowerExtension.real.powDefined z p ∧
      PowerExtension.real.pow (a * z) p = PowerExtension.real.pow a p * PowerExtension.real.pow z p := by
  change 0 < a at ha
  refine ⟨Or.inl ha, ?_⟩
  rcases h with hs | ⟨h0, k, rfl⟩
  · have hz := pos_of_mul_pos_right hs ha.le
    exact ⟨Or.inl hz, Real.mul_rpow ha.le hz.le⟩
  · exact ⟨Or.inr ⟨right_ne_zero_of_mul h0, k, rfl⟩, by simp only [PowerDerivativeLaws.real.pow_int, mul_zpow]⟩

private theorem complex_positive_scale (a z p : ℂ) (ha : FieldInterpretation.complex.lt 0 a)
    (h : PowerExtension.complex.powDefined (a * z) p) :
    PowerExtension.complex.powDefined a p ∧ PowerExtension.complex.powDefined z p ∧
      PowerExtension.complex.pow (a * z) p = PowerExtension.complex.pow a p * PowerExtension.complex.pow z p := by
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  have hz := right_ne_zero_of_mul (PowerDerivativeLaws.complex.ne_zero _ _ h)
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  refine ⟨Or.inl (Or.inl (by simpa using hr)), ?_, ?_⟩
  · rcases h with h | ⟨-, k, hk⟩
    · refine Or.inl ?_
      rw [Complex.mem_slitPlane_iff] at h ⊢
      simpa [hr, hr.ne'] using h
    · exact Or.inr ⟨hz, k, hk⟩
  · change ((r : ℂ) * z) ^ p = (r : ℂ) ^ p * z ^ p
    rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hr0 hz), Complex.cpow_def_of_ne_zero hr0,
      Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, ← Complex.exp_add,
      Complex.ofReal_log hr.le]
    ring_nf

/-- Positive real scaling preserves definedness, also over the complex slit plane. -/
theorem normalized_binomial_constant_scale_holds_real (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents .real .real "x" cs (normalizedBinomialProduct left U₀ W)
      (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")) [("I1", normalizedBinomialProduct left V₀ W)] :=
  normalized_binomial_constant_scale_holds InterpretationLaws.real real_positive_scale left W

theorem normalized_binomial_constant_scale_holds_complex (left : Bool) (W : Expr) :
    ReductionHoldsForAllExponents .complex .complex "x" cs (normalizedBinomialProduct left U₀ W)
      (.app2 .mul (.pow (.var "a") (.var "p")) (.var "I1")) [("I1", normalizedBinomialProduct left V₀ W)] :=
  normalized_binomial_constant_scale_holds InterpretationLaws.complex complex_positive_scale left W

end OSR.Toolkit

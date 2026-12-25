module

public import OSR.Rubi.Chapter03.Section03_03.StatedRule061WithExchangedLogarithm
public import OSR.Toolkit.ExchangedLogarithms
import OSR.FractionalPower.Toolkit

@[expose] public section

/-!
# Another term in a logarithm: worked and must-fail tests

* `quotient_half`: `(1/4)^(1/2) = 1^(1/2) 4^(-1/2)`.
* `fourth_power_half`: `((-3)^4)^(1/2) = (-3)^(4 (1/2))`: here `m n` is an even integer.
* `square_half_fails`: must fail for `m = 2` and `n = 1/2`: `((-1)^2)^(1/2)` is no `(-1)^(2 (1/2))`.
* `square_half_not_covered`: RUBI 3.3 #61 over ℝ doesn't cover `m = 2` and `n = 1/2`.
-/

namespace OSRTest.ExchangedLogarithms

open OSR OSR.FractionalPower OSR.Toolkit

theorem quotient_half : ((1 : ℝ) * 4⁻¹) ^ (1 / 2 : ℝ) = 1 ^ (1 / 2 : ℝ) * 4 ^ (-(1 / 2) : ℝ) :=
  (real_power_of_quotient (by norm_num) (.inl one_pos) (.inl four_pos)).2

theorem fourth_power_half :
    (1 : ℝ) ^ (1 / 2 : ℝ) * (-3) ^ ((4 : ℝ) * (1 / 2)) = (1 * (-3) ^ (4 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h : (-3 : ℝ) ^ (4 : ℝ) = 81 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact (real_power_of_scaled_power (.inl one_pos) (.inr ⟨by norm_num, 4, by norm_num⟩)
    (.inl (by rw [h]; norm_num)) (.inr (.inr ⟨1, by norm_num⟩))).2

/-- Must fail: the two terms differ for `m = 2`, `n = 1/2`, and a negative `z`. -/
theorem square_half_fails :
    (1 : ℝ) ^ (1 / 2 : ℝ) * (-1) ^ ((2 : ℝ) * (1 / 2)) ≠ (1 * (-1) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have h : (-1 : ℝ) ^ (2 : ℝ) = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [h, show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.rpow_one, one_mul, Real.one_rpow, one_mul]
  norm_num

/-- The parameters `m = 2` and `n = 1/2`. -/
noncomputable def parameters : String → ℝ
  | "m" => 2
  | "n" => 1 / 2
  | _ => 1

open OSR.Rubi in
/-- Must fail: `m = 2` and `n = 1/2` don't meet the conditions. -/
theorem square_half_not_covered : ¬ ∀ c ∈ rubi03_03Rule061FunctionTimesPowerOfLinearInLogOfLinearPowerRewritingCorrectedOverReals.conditions,
    ConditionHoldsWithPowers FieldInterpretation.real PowerExtension.real parameters c := by
  intro h
  have half : evalWithPowers FieldInterpretation.real PowerExtension.real parameters (.pow (.int 2) (.int (-1))) = 2⁻¹ := by
    refine (PowerDerivativeLaws.real.pow_int _ (-1)).trans ?_
    norm_num [evalWithPowers]
  have not_half : ¬∃ k : ℤ, (1 / 2 : ℝ) = k := by
    rintro ⟨k, hk⟩
    have h₁ : ((2 * k : ℤ) : ℝ) = (1 : ℤ) := by
      push_cast
      linarith
    have h₂ : 2 * k = 1 := Int.cast_injective h₁
    omega
  rcases h _ (List.mem_cons_of_mem _ List.mem_cons_self) with ⟨-, k, hk⟩ | ⟨-, h₁⟩ | ⟨-, k, hk⟩
  · exact not_half ⟨k, (FieldInterpretation.real.toInt?_eq _ _).1 hk⟩
  · refine h₁ ⟨1, (FieldInterpretation.real.toInt?_eq _ _).2 ?_⟩
    change (2 : ℝ) * evalWithPowers FieldInterpretation.real PowerExtension.real parameters (.pow (.int 2) (.int (-1))) = _
    rw [half]
    norm_num
  · refine not_half ⟨k, Eq.trans ?_ ((FieldInterpretation.real.toInt?_eq _ _).1 hk)⟩
    change _ = (2 : ℝ) * (1 / 2) *
      evalWithPowers FieldInterpretation.real PowerExtension.real parameters (.pow (.int 2) (.int (-1)))
    rw [half]
    norm_num

end OSRTest.ExchangedLogarithms

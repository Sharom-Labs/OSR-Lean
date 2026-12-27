module

public import OSR.FractionalPower.PrincipalValues.TurnedBranch
public import OSR.FractionalPower.PrincipalValues.TurnedBranchLaws
public import OSR.Toolkit.QuarticOrderExpansion
import OSR.Toolkit.BranchCuts

@[expose] public section

/-!
# Quarter powers with the turned branch

`quartic_coordinate_complex` for the turned branch: off the turned cut `x^(n/4)`, `x^(n/2)`, and `x^n` fit together for every `n`.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus OSR.Toolkit

theorem quartic_coordinate_turned (E : HeadInterpretation ℂ) (δ : ℝ) {x n : ℂ} (h0 : x ≠ 0) (hx : x * turn δ ∈ Complex.slitPlane) :
    QuarticCoordinate (PowerExtension.turned E δ) x n := by
  refine ⟨.inl hx, ⟨.inl hx, ?_⟩, ?_, fun m _ => ⟨.inl hx, ?_⟩⟩
  · change turnedPower δ x (n * 2⁻¹) = turnedPower δ x (n * 4⁻¹) ^ (2:ℕ)
    rw [turnedPower_eq_exp h0, turnedPower_eq_exp h0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · change turnedPower δ x n = turnedPower δ x (n * 4⁻¹) ^ (4:ℕ)
    rw [turnedPower_eq_exp h0, turnedPower_eq_exp h0, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  · change turnedPower δ x (m + -1 * n * 4⁻¹) = turnedPower δ x m * (turnedPower δ x (n * 4⁻¹))⁻¹
    rw [turnedPower_eq_exp h0, turnedPower_eq_exp h0, turnedPower_eq_exp h0, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    ring

/-- Where an expression with the domain `x` off the cut has a value, `x` is off the turned cut. -/
theorem termIsDefined_and_quarticCoordinate_of_undefinedOnBranchCutsOf_x (E : HeadInterpretation ℂ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1)
    {ρ : String → ℂ} {F : Expr} (n : ℂ)
    (h : TermIsDefined (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) ρ (undefinedOnBranchCutsOf F [.var "x"])) :
    TermIsDefined (FieldInterpretation.turned E δ) (PowerExtension.turned E δ) ρ F ∧ QuarticCoordinate (PowerExtension.turned E δ) (ρ "x") n := by
  have L := InterpretationLaws.turned_of_pos E h0 h1
  have h := (definedWithPowers_undefinedOnBranchCutsOf (Off := fun u => (PowerExtension.turned E δ).powDefined u (1 / 2)) (fun _ => Iff.rfl) F
    [.var "x"]).1 ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have hx : (PowerExtension.turned E δ).powDefined (ρ "x") (1 / 2) := by
    simpa only [evalWithPowers] using (h.2 (.var "x") List.mem_cons_self).2
  exact ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1, quartic_coordinate_turned E δ (L.pow.ne_zero _ _ hx)
    (hx.resolve_right fun h => h.2.elim fun k hk => one_half_ne_int k hk)⟩

/-- The value of an expression does not change with its domain. -/
theorem exprValue_undefinedOnBranchCutsOf_x {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (ρ : String → 𝕜) (F : Expr) :
    exprValue I P ρ (undefinedOnBranchCutsOf F [.var "x"]) = exprValue I P ρ F := by
  rw [← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ _).1, ← (L.evalWithPowers_eq_exprValue_and_defined_iff ρ F).1,
    evalWithPowers_undefinedOnBranchCutsOf]

section

variable {E : HeadInterpretation ℂ} {env : String → ℂ}

/-- If `n / 4` is an integer, `n / 2` is one. -/
theorem quarter_powers_follow {k : ℤ} (hk : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))) = k) :
    ∀ e ∈ [(.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))], ∃ k : ℤ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e = k := by
  have L := InterpretationLaws.complexWithHeads E
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, exprValue, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk ⊢
  exact ⟨⟨k, hk⟩, 2 * k, by push_cast; linear_combination 2 * hk⟩

/-- If `n / 4` and `m` are integers, `n / 2` and `m - n / 4` are. -/
theorem quarter_powers_follow_shifted {k : ℤ} (hk : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))) = k)
    (hm : ∃ j : ℤ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (.var "m") = j) :
    ∀ e ∈ [(.app2 .mul (.var "n") (.pow (.int 4) (.int (-1)))), (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))),
      (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.pow (.int 4) (.int (-1)))))], ∃ k : ℤ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env e = k := by
  obtain ⟨j, hj⟩ := hm
  have L := InterpretationLaws.complexWithHeads E
  simp only [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, exprValue, zpow_neg, zpow_ofNat, pow_one, Int.cast_ofNat, Int.cast_neg,
    Int.cast_one, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk hj ⊢
  exact ⟨⟨k, hk⟩, ⟨2 * k, by push_cast; linear_combination 2 * hk⟩, j - k, by push_cast; linear_combination hj - hk⟩

end

end OSR.FractionalPower

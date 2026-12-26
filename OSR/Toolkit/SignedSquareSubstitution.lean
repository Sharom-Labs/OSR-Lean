module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.FractionalRoots
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.SubstitutionValues
import OSR.Toolkit.SymbolicExponents

@[expose] public section

/-! # The real change of variable `y = x²` on either half-line -/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The residual power for the substitution `y = x²` in `x^m B(x²)`. -/
def signedSquareResidual (B : Expr) : Expr :=
  .app2 .mul (.pow (.var "x") (.app2 .mul (.app2 .add (.var "m") (.int (-1))) (.pow (.int 2) (.int (-1))))) B

/-- The constant on each half-line, including the orientation of `x ↦ x²`. -/
def signedSquareFactor : Expr :=
  let x := Expr.var "x"
  .app2 .mul (.pow (.int 2) (.int (-1)))
    (.pow (.app2 .mul x (.pow (.app1 .abs x) (.int (-1)))) (.app2 .add (.var "m") (.int (-1))))

private theorem sign_factor_power {v m : ℝ} (h : RealPowerIsDefined v m) :
    RealPowerIsDefined (v * |v|⁻¹) (m + -1) ∧
      v ^ m = 2⁻¹ * (v * |v|⁻¹) ^ (m + -1) * ((v ^ 2) ^ ((m + -1) * 2⁻¹) * (2 * v)) := by
  have h' : RealPowerIsDefined v (m + -1) := by
    simpa only [Int.cast_one, mul_one] using h.sub_int 1
  have he : v ^ (m + -1) = (v * |v|⁻¹) ^ (m + -1) * |v| ^ (m + -1) := by
    rcases h' with hv | ⟨hv, j, hj⟩
    · simp [abs_of_pos hv, hv.ne', Real.one_rpow]
    · rw [hj, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, ← mul_zpow,
        mul_assoc, inv_mul_cancel₀ (abs_ne_zero.2 hv), mul_one]
  refine ⟨?_, ?_⟩
  · rcases h' with hv | ⟨hv, j, hj⟩
    · exact .inl (mul_pos hv (inv_pos.2 (abs_pos.2 hv.ne')))
    · exact .inr ⟨mul_ne_zero hv (inv_ne_zero (abs_ne_zero.2 hv)), j, hj⟩
  · have hsplit := h.split 1
    simp only [Int.cast_one, mul_one, Real.rpow_one] at hsplit
    rw [hsplit, sq_rpow_half, he]
    ring

/-- Transfer a body `x^m B(x²)` to `y^((m-1)/2) B(y)` without parity tests.
The extra factor supplies the derivative's orientation and is constant near
all points where `x^m` has a real value. -/
theorem real_signed_square_substitution (E : HeadInterpretation ℝ) {F B : Expr} {cs : List Condition}
    (hB : ∀ env : String → ℝ, ∀ v : ℝ,
      let I := FieldInterpretation.real.withHeadInterpretation E
      let P := PowerExtension.realWithHeads E
      TermIsDefined I P (Function.update env "x" v) F →
        RealPowerIsDefined v (env "m") ∧ TermIsDefined I P (Function.update env "x" (v ^ 2)) B ∧
        exprValue I P (Function.update env "x" v) F =
          v ^ env "m" * exprValue I P (Function.update env "x" (v ^ 2)) B) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" cs F (.app2 .mul signedSquareFactor (.var "I1"))
      [("I1", signedSquareResidual B)] [("I1", .pow (.var "x") (.int 2))] := by
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env _ t hF => ?_
  have ht := (hB env t hF.self_of_nhds.1).1.ne_zero
  refine ⟨2⁻¹ * (|t| / t) ^ (env "m" + -1), fun v => 2 * v, ?_⟩
  filter_upwards [hF, eventually_abs_eq_sign_mul ht] with v hv habs
  obtain ⟨hm, hG, he⟩ := hB env v hv.1
  obtain ⟨hs, hd⟩ := sign_factor_power hm
  have eh : v * |v|⁻¹ = |t| / t := by
    have hs : (|t| / t) * (|t| / t) = 1 := by rw [← sq, div_pow, sq_abs, div_self (pow_ne_zero 2 ht)]
    apply (mul_inv_eq_iff_eq_mul₀ (abs_ne_zero.2 hm.ne_zero)).2
    rw [habs.2, ← mul_assoc, hs, one_mul]
  simp only [signedSquareResidual, signedSquareFactor, TermIsDefined, exprValue, Function.update_self,
    Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true, and_true, true_and, Int.cast_neg,
    Int.cast_one, Int.cast_ofNat, forall_const, zpow_neg_one, zpow_natCast,
    realWithHeads_pow, pow_defined_iff_real, withHeadInterpretation_abs, withHeadInterpretation_abs_defined,
    Int.reduceLT, abs_ne_zero, imp_true_iff, Nat.cast_ofNat, two_ne_zero, Expr.closed, Bool.false_and, Bool.false_eq_true, false_and, false_or, or_false, false_implies, ite_false, not_false_eq_true] at *
  refine ⟨⟨hasStrictDerivAt_square v, mul_ne_zero two_ne_zero hm.ne_zero⟩,
    ⟨⟨hm.ne_zero, hs⟩, by rw [eh]⟩, ⟨.inl (sq_pos_of_ne_zero hm.ne_zero), hG⟩, ?_⟩
  rw [he, hd, eh]
  ac_rfl

end OSR.Toolkit

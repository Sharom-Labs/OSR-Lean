module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRules002To033
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Quadratic powers at zero intercept -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- When `a = 0`, the three-halves integrand has degree `-3` on every
source chart. Multiplying it by `-x/2` avoids the written divisor `a`. -/
def rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept : CalculusRule :=
  {rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm with
    id := rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.id ++ "AtZeroIntercept"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:2"
    result := .app2 .mul (.app2 .mul (.int (-1)) (.pow (.int 2) (.int (-1))))
      (.app2 .mul (.var "x") rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm.body)
    description := "Integrate the three-halves quadratic power at zero intercept without dividing by the intercept."
    conditions := [.eq (.var "a") (.int 0)] }

private theorem three_halves_at_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x"
      rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.conditions
      rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.body
      rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.result := by
  intro env hc t hF
  simp only [rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept,
    rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.mem_singleton, forall_eq,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), L.pow.pow_two, L.pow.pow_neg_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, true_and] at hc hF ⊢
  simp only [hc, zero_add] at hF ⊢
  refine ⟨hF.mono fun v hv => ⟨hv.1.2.1, hv⟩, ?_⟩
  let b := env "b"
  let p : 𝕜 := 3 * 2⁻¹
  have H := hF.self_of_nhds
  have hp : P.powDefined (b * t ^ 2) p := by
    refine H.1.2.2.resolve_left ?_
    rintro ⟨_, n, hn, _⟩
    exact InterpretationLaws.not_exists_int_and_of_not_dvd (𝕜 := 𝕜) (e := p) (Q := fun _ => True) 3 2 (by decide)
      (by norm_num [p])
      (by exact (⟨n, (I.toInt?_eq _ _).1 hn, trivial⟩ : ∃ k : ℤ, p = (k : 𝕜) ∧ True))
  have hbase : b * t ^ 2 ≠ 0 := L.pow.ne_zero _ _ hp
  have hg : P.pow (b * t ^ 2) p ≠ 0 := by
    rcases H.2 with ⟨_, n, hn, h⟩ | h
    · have hn' : I.toInt? (-1 : 𝕜) = some (-1) := by
        exact_mod_cast I.toInt?_cast (-1)
      rw [hn'] at hn
      cases hn
      exact h (by decide)
    · exact L.pow.ne_zero _ _ h
  have hf : HasDerivAt (fun v : 𝕜 => b * v ^ 2) (b * (2 * t)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_mul b)
  have hd := (L.pow.hasDerivAt_comp_div (f := fun v : 𝕜 => b * v ^ 2) hp hf).inv hg
  have result := ((hasDerivAt_id' t).mul hd).const_mul (-1 * (2 : 𝕜)⁻¹)
  apply result.congr_deriv
  change -1 * (2 : 𝕜)⁻¹ * (1 * (P.pow (b * t ^ 2) p)⁻¹ +
    t * (-(p * P.pow (b * t ^ 2) p * (b * (2 * t)) / (b * t ^ 2)) / P.pow (b * t ^ 2) p ^ 2)) =
    (P.pow (b * t ^ 2) p)⁻¹
  have hb := left_ne_zero_of_mul hbase
  have ht : t ≠ 0 := by intro h; simp [h] at hbase
  generalize P.pow (b * t ^ 2) p = u at hg ⊢
  dsimp [p]
  field_simp
  ring

/-- The zero-intercept primitive holds everywhere the written real source is defined locally. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept_holds_real :
    rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| three_halves_at_zero InterpretationLaws.real

/-- The same primitive works on every complex source chart without choosing a square root of `b`. -/
theorem rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept_holds_complex :
    rubi01_01_02_01Rule002OneOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| three_halves_at_zero InterpretationLaws.complex

/-- At zero intercept the original negative half-integer orders are homogeneous,
so no residual integral is needed. -/
def rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept : CalculusRule :=
  {rubi01_01_02_01Rule003QuadraticBinomialPowerReduction with
    id := rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.id ++ "AtZeroIntercept"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p.m:3"
    shape := .antideriv
    result := .app2 .mul (.app2 .mul (.var "x") rubi01_01_02_01Rule003QuadraticBinomialPowerReduction.body)
      (.pow (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1)) (.int (-1)))
    integrals := []
    description := "Integrate the zero-intercept quadratic power as a homogeneous function."
    conditions := [.eq (.var "a") (.int 0), .int (.app2 .add (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1))))), .gt (.int 0) (.app2 .add (.var "p") (.app2 .mul (.int 3) (.pow (.int 2) (.int (-1)))))] }

private theorem quadratic_power_at_zero {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hne : ∀ z : 𝕜, I.lt (z + 3 * 2⁻¹) 0 → 2 * z + 1 ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept.conditions
      rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept.body rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept.result := by
  intro env hc t hF
  simp only [rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept, rubi01_01_02_01Rule003QuadraticBinomialPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    L.pow.pow_two, L.pow.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true] at hc hF ⊢
  simp only [hc.1, zero_add, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or] at hF ⊢
  let b := env "b"
  let p := env "p"
  have hden : 2 * p + 1 ≠ 0 := hne p hc.2.2.1.2
  refine ⟨hF.mono fun v hv => ⟨hv, Or.inr (L.pow.defined_neg_one hden)⟩, ?_⟩
  have hp : P.powDefined (b * t ^ 2) p := hF.self_of_nhds.2
  have hbase : b * t ^ 2 ≠ 0 := L.pow.ne_zero _ _ hp
  have hf : HasDerivAt (fun v : 𝕜 => b * v ^ 2) (b * (2 * t)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_mul b)
  have hd := L.pow.hasDerivAt_comp_div (f := fun v : 𝕜 => b * v ^ 2) hp hf
  apply (((hasDerivAt_id' t).mul hd).mul_const (2 * p + 1)⁻¹).congr_deriv
  change (1 * P.pow (b * t ^ 2) p + t * (p * P.pow (b * t ^ 2) p * (b * (2 * t)) / (b * t ^ 2))) *
    (2 * p + 1)⁻¹ = P.pow (b * t ^ 2) p
  have hb := left_ne_zero_of_mul hbase
  have ht : t ≠ 0 := by intro h; simp [h] at hbase
  generalize P.pow (b * t ^ 2) p = u
  calc
    _ = ((2 * p + 1) * u) * (2 * p + 1)⁻¹ := by
      congr 1
      field_simp
      ring
    _ = u := by rw [mul_comm (2 * p + 1) u, mul_assoc, mul_inv_cancel₀ hden, mul_one]

theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept_holds_real :
    rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| quadratic_power_at_zero InterpretationLaws.real (by
    intro z hz h
    change z + 3 * 2⁻¹ < 0 at hz
    linarith)

theorem rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept_holds_complex :
    rubi01_01_02_01Rule003QuadraticBinomialPowerReductionAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| quadratic_power_at_zero InterpretationLaws.complex (by
    intro z hz h
    have hz1 : z + 3 * 2⁻¹ = 1 := by linear_combination (1 / 2 : ℂ) * h
    rw [hz1] at hz
    norm_num [FieldInterpretation.complex] at hz)

end OSR.Rubi

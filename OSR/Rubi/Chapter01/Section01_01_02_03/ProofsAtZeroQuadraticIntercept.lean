module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # The quadratic numerator at zero intercept -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- With `a = 0`, the printed determinant and exponent tests force `p = -3/2`.
The numerator terms have degrees `-3` and `-1`, respectively, so the
second term needs a logarithm. -/
def rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept : CalculusRule :=
  {rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm with
    id := "integration.rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.3 (a+b x^2)^p (c+d x^2)^q.m:18"
    result :=
      let Q := Expr.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))
      .app2 .mul (.app2 .mul (.var "x") (.pow Q (.var "p")))
        (.app2 .mul (.pow (.int 2) (.int (-1)))
          (.app2 .add (.app2 .mul (.int (-1)) (.var "c"))
            (.app2 .mul (.app2 .mul (.var "d") (.pow (.var "x") (.int 2))) (.app1 .ln Q))))
    description := "Integrate the two homogeneous terms without dividing by the quadratic intercept."
    conditions := [.eq (.var "a") (.int 0),
      .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int (0)), .eq (.app2 .add (.app2 .mul (.var "a") (.var "d")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "c")) (.app2 .add (.app2 .mul (.int (2)) (.var "p")) (.int (3))))) (.int (0))] }

private theorem holds_at_zero_intercept {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hlog : ∀ u q, 2 * q + 3 = 0 → P.powDefined u q →
      I.lnDefined u ∧ HasDerivAt I.ln u⁻¹ u) :
    AntiderivativeHoldsForAllExponents I P "x"
      rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept.conditions
      rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept.body
      rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept.result := by
  intro env hc t hF
  simp only [rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept,
    rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    L.pow.pow_two, L.pow.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or] at hc hF ⊢
  simp only [hc.1, zero_add, zero_mul, mul_zero, add_zero, neg_one_mul] at hc hF ⊢
  have hpc : 2 * env "p" + 3 = 0 :=
    (mul_eq_zero.mp hc.2.2.1).resolve_left (by simpa only [neg_mul, neg_ne_zero] using hc.2.1)
  refine ⟨hF.mono fun v hv => ?_, ?_⟩
  · exact ⟨hv.1, Or.inr (L.pow.defined_neg_one (by norm_num)), hv.2, hv.2, (hlog _ _ hpc hv.1.2).1⟩
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let q := env "p"
  have hp : P.powDefined (b * t ^ 2) q := hF.self_of_nhds.1.2
  have hbase : b * t ^ 2 ≠ 0 := L.pow.ne_zero _ _ hp
  have hf : HasDerivAt (fun v : 𝕜 => b * v ^ 2) (b * (2 * t)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_mul b)
  have hd := L.pow.hasDerivAt_comp_div (f := fun v : 𝕜 => b * v ^ 2) hp hf
  have hl := HasDerivAt.comp (h := fun v : 𝕜 => b * v ^ 2) t (hlog _ _ hpc hp).2 hf
  have hx := ((hasDerivAt_id' t).pow 2).const_mul d
  have hres := ((hasDerivAt_id' t).mul hd).mul (((hx.mul hl).const_add (-c)).const_mul (2 : 𝕜)⁻¹)
  apply hres.congr_deriv
  have hb := left_ne_zero_of_mul hbase
  have ht : t ≠ 0 := by intro h; simp [h] at hbase
  have hq : q = -3 / 2 := by linear_combination (1 / 2 : 𝕜) * hpc
  change _ = P.pow (b * t ^ 2) q * (c + d * t ^ 2)
  simp only [Pi.mul_apply, Pi.pow_apply, Function.comp_apply, Nat.reduceSub, pow_one, mul_one]
  generalize P.pow (b * t ^ 2) q = u
  rw [hq]
  field_simp
  ring

private theorem nonintegral_three_halves {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {q : 𝕜} (hq : 2 * q + 3 = 0) : ¬ ∃ k : ℤ, q = k := by
  intro h
  refine InterpretationLaws.not_exists_int_and_of_not_dvd (e := q) (Q := fun _ => True) (-3) 2 (by decide) ?_ ?_
  · push_cast
    linear_combination hq
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, hk, trivial⟩

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept_holds_real :
    rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| holds_at_zero_intercept InterpretationLaws.real fun u q hq hu => by
    have hp : 0 < u := hu.resolve_right fun h => nonintegral_three_halves hq h.2
    exact ⟨hp, Real.hasDerivAt_log hp.ne'⟩

theorem rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept_holds_complex :
    rubi01_01_02_03Rule018QuadraticBinomialPowerTimesQuadraticBinomialClosedFormAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| holds_at_zero_intercept InterpretationLaws.complex fun u q hq hu => by
    have hp : u ∈ Complex.slitPlane := hu.resolve_right fun h => nonintegral_three_halves hq h.2
    exact ⟨Complex.slitPlane_ne_zero hp, Complex.hasDerivAt_log hp⟩

end OSR.Rubi

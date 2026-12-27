module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_07.StatedRules001To014AndVersion4_16Rules003To011
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.1.7: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus

/-- `rubi1117r11` with the conditions `d ≠ 0`, `f ≠ 0`, `h ≠ 0` and `2 m + 3 ≠ 0`. -/
def rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate : CalculusRule :=
  { rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting with
    id := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.id ++ "Nondegenerate"
    conditions := [.int (.app2 .mul (.int 2) (.var "m")),
    .gt (.var "m") (.int 0)] ++ [.ne (.var "d") (.int 0), .ne
      (.var "f") (.int 0), .ne (.var "h") (.int 0), .ne (.app2 .add (.app2 .mul (.int 2) (.var
      "m")) (.int 3)) (.int 0)] }

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.1.7 #11: lowering `m` by 1. -/
theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.conditions
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.body
        rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.result
      rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "A" = A, env "B" = B, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "m" = m at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hba, ⟨⟨hbb, hbc⟩, hbd⟩, hbe⟩ := hF
  obtain ⟨hi1, ho1, hn1, hn2, hn3, hn4⟩ := hcs
  have ho1n := oc.ne _ _ ho1
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb2 := ic.root_sq _ hbb.self_of_nhds
  have hbc2 := ic.root_sq _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  obtain ⟨⟨hbea0, hbeb0⟩, hbec0⟩ :=
    hbe.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  refine ⟨by tauto, fun Φ h1 => ⟨by tauto, ?_⟩⟩
  refine (h1.const_mul _).congr_deriv ?_
  have hp1 : P.pow (a + b * t) (m + (-1)) = P.pow (a + b * t) m / (a + b * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1]
  clear hba hbb hbc hbd hbe hd1 h1 hp1
  generalize P.pow (a + b * t) (m + (-1)) = W1 at *
  generalize I.root (c + d * t) 2 = z1 at *
  generalize I.root (e + f * t) 2 = z2 at *
  generalize I.root (g + h * t) 2 = z3 at *
  generalize P.pow (a + b * t) m = W2 at *
  generalize hz1 : a + b * t = z1 at *
  generalize hw1 : 2 * m + 3 = w1 at *
  field_simp
  subst hw1 hz1
  grind

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_real : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponents .real
  :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.HoldsOffAllCuts
  .complex :=
  rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex

theorem rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_complex : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate.HoldsForAllExponents
  .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_off_all_cuts

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting_holds_complex : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0))]
    (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting_holds_real : rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate) rfl [(.ne (.app2 .add (.app2 .mul (.int 2) (.var "m")) (.int 3)) (.int 0))]
    (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting, rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate]) (by
      intro env h
      have h0 := h (.int (.app2 .mul (.int 2) (.var "m"))) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      have h1 := h (.gt (.var "m") (.int 0)) (by simp [rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewriting])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_01_01_07Version4_16Rule011LinearPowerTimesLinearOverThreeSqrtsOfLinearRewritingNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "p" = p, env "b" = b, env "q" = q, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain ⟨⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * p) (r := P.pow x p ^ k1) k1 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H8 H7
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2]
  have hn1 : P.pow x p * a + P.pow x q
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H9) (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q) (e := (k1 : 𝕜)) (r := (P.pow x p
      * a + P.pow x q * b) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q = (P.pow x p * a + P.pow x q * b) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H7)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = ((P.pow x p * a + P.pow x q
        * b)) / (P.pow x p) by (generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H7))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H7) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b) ^ k1
      * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) = (P.pow x p * a + P.pow x q * b)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp3.2, hp4.2]
  refine ⟨⟨hp1.1, hp2.1, hp4.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H7))
  generalize P.pow x p = X1 at *
  generalize P.pow x q = X2 at *
  generalize X1 ^ k1 = X3 at *
  generalize (X1 * a + X2 * b) ^ k1 = X4 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.HoldsOffAllCuts .complex := rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule007FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.conditions rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.body rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.result rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, Int.cast_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "p" = p, env "b" = b, env "q" = q, env "c" = c,
      env "r" = r, env "n" = n at *
  obtain ⟨⟨k1, rfl⟩, -, -, H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨⟨⟨H9, H10⟩, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := (k1 : 𝕜) * p) (r := P.pow x p ^ k1) k1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := q + -1 * p) (r := P.pow x q * (P.pow x p)⁻¹) 1 (-1) 0 H10 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := r + -1 * p) (r := P.pow x r * (P.pow x p)⁻¹) 1 (-1) 0 H11 H9
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2]
  have hn1 : P.pow x p * a + P.pow x q * b + P.pow x r
      * c ≠ 0 := fun h => (L.pow.ne_zero _ _ H12) (by linear_combination h)
  have hp4 := L.pow_eq_of_zpow_eq (v := a * P.pow x p + b * P.pow x q + c
      * P.pow x r) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (by
      rw [show a * P.pow x p + b * P.pow x q + c * P.pow x r = (P.pow x p * a + P.pow x q
          * b + P.pow x r * c) by ring, ])
  have hx1 : P.pow x p ≠ 0 := (L.pow_ne H9)
  have hn2 : a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) ≠ 0 := by
    rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = ((P.pow x p
        * a + P.pow x q * b + P.pow x r
        * c)) / (P.pow x p) by (generalize P.pow x r = X3 at *; generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp)]
    exact div_ne_zero (hn1) ((L.pow_ne H9))
  have hz1 : P.pow x p ^ (-k1) = (P.pow x p ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H9) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r
      * (P.pow x p)⁻¹)) (e := (k1 : 𝕜)) (r := (P.pow x p * a + P.pow x q * b + P.pow x r
      * c) ^ k1 * (P.pow x p ^ k1)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show a + b * (P.pow x q * (P.pow x p)⁻¹) + c * (P.pow x r * (P.pow x p)⁻¹) = (P.pow x p
          * a + P.pow x q * b + P.pow x r * c)
          * P.pow x p ^ (-1 : ℤ) by (generalize P.pow x r = X3 at *; generalize P.pow x q = X2 at *; generalize P.pow x p = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x p), show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  simp only [hp4.2, hp5.2]
  refine ⟨⟨hp1.1, ⟨hp2.1, hp3.1⟩, hp5.1⟩, ?_⟩
  have hx2 : P.pow x p ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H9))
  generalize P.pow x p = X1 at *
  generalize P.pow x q = X2 at *
  generalize P.pow x r = X3 at *
  generalize X1 ^ k1 = X4 at *
  generalize (X1 * a + X2 * b + X3 * c) ^ k1 = X5 at *
  field_simp

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_real : rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .real := rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts : rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.HoldsOffAllCuts .complex := rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_complex : rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_01_01_07Version4_16Rule008FunctionTimesPowerOfXPowerSumRewriting_holds_off_all_cuts

end

end OSR.Rubi

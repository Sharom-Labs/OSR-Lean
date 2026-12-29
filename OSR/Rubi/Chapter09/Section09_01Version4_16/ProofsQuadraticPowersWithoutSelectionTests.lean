module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_01Version4_16.StatedVersion4_16Rules009To027
public import OSR.Toolkit.LinearCombination

public import OSR.Toolkit.RealWrittenSquareFactor
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter09.Section09_01Version4_16.ProofsVersion4_16Rules009To027ByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Stated.Common
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Factor a perfect square without order-direction tests -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

def rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests : CalculusRule := { rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting with
    id := "integration.rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests"
    conditions := [.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "c") (.int 0)] }

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.conditions rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.body rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.result rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests, rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hq1, ⟨k1, rfl⟩, H4⟩ := hc
  have hn1 : (-1) * 4 * c ≠ 0 := by
    rw [show (-1) * 4 * c = (-4) * c by ring]
    exact mul_ne_zero (by norm_num) (H4)
  obtain rfl : a = -b ^ 2 / ((-1) * 4 * c) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  have hn2 : b + 2 * c * x ≠ 0 := fun h => (L.pow.ne_zero _ _ hF) (by
    rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) * ((b + 2 * c
        * x) / (4 * c)) by (field_simp; ring), h, zero_mul])
  have hz1 : (b + 2 * c * x) ^ (2 * k1) = ((b + 2 * c
      * x) ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) hn2 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero,
      mul_one])
  have hz2 : (2 : 𝕜) ^ (-(2
      * k1)) = (((2 : 𝕜) ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (by norm_num) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hz3 : c ^ (-k1) = (c ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H4 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp1 := L.pow_eq_of_zpow_eq (v := -b ^ 2 / ((-1) * 4 * c) + b * x + c
      * x ^ 2) (e := (k1 : 𝕜)) (r := ((b + 2 * c * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹
      * (c ^ k1)⁻¹) k1 (L.pow.ne_zero _ _ hF)
      (by ring) (by
      rw [show -b ^ 2 / ((-1) * 4 * c) + b * x + c * x ^ 2 = (b + 2 * c * x) ^ (2 : ℤ)
          * (2 : 𝕜) ^ (-2 : ℤ) * c ^ (-1 : ℤ) by (field_simp; ring), mul_zpow, mul_zpow,
          ← zpow_mul (b + 2 * c * x), ← zpow_mul (2 : 𝕜), ← zpow_mul c,
          show (2 : ℤ) * k1 = 2 * k1 by ring, show (-2 : ℤ) * k1 = -(2 * k1) by ring,
          show (-1 : ℤ) * k1 = -k1 by ring, hz1, hz2, hz3])
  have hn3 : b * 2⁻¹ + c * x ≠ 0 := by
    rw [show b * 2⁻¹ + c * x = (1 / 2) * (b + 2 * c * x) by ring]
    exact mul_ne_zero (by norm_num) (hn2)
  have hp2 := L.pow_eq_of_zpow_eq (v := b * 2⁻¹ + c * x) (e := 2 * (k1 : 𝕜)) (r := ((b + 2 * c
      * x) ^ k1) ^ 2 * (((2 : 𝕜) ^ k1) ^ 2)⁻¹) (2 * k1) (hn3)
      (by push_cast; ring) (by
      rw [show b * 2⁻¹ + c * x = (b + 2 * c * x) * (2 : 𝕜) ^ (-1 : ℤ) by (field_simp), mul_zpow,
          ← zpow_mul (2 : 𝕜), show (-1 : ℤ) * (2 * k1) = -(2 * k1) by ring, hz1, hz2])
  have hp3 := L.pow_eq_of_zpow_eq (v := c) (e := (k1 : 𝕜)) (r := c ^ k1) k1 (H4)
      (by ring) (rfl)
  simp only [hp1.2, hp2.2, hp3.2, and_true]
  exact ⟨hp2.1, hp3.1, (zpow_ne_zero k1 H4)⟩

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests_holds_real : rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.HoldsForAllExponents .real := rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests_holds_complex : rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi09_01Version4_16Rule026FunctionTimesQuadraticPowerRewritingWithoutSquareSelectionTests_holds_of_laws InterpretationLaws.complex

def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests : CalculusRule := { rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting with
    id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "p"),
    .ne (.var "c") (.int 0)] }

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.conditions rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.body rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.result
        rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "p")) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests]))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests]))
  have hn := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by
      simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests]))
  simp only [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests, rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hq hp h0 hn hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p,
      env "u" = u at *
  obtain ⟨k, rfl⟩ := hp
  subst hn
  obtain ⟨⟨h1, h3⟩, h2⟩ := hF
  have hz := (L.alg.mul_int _ _ 2 h1).2
  rw [show n * ((2 : ℤ) : 𝕜) = 2 * n by push_cast; ring] at hz
  rw [hz] at h2 ⊢
  generalize P.pow x n = y at *
  have e : a + b * y + c * y ^ (2 : ℤ) = c⁻¹ * (b * 2⁻¹ + c * y) ^ 2 := by
    field_simp; norm_cast; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * y ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * y) (2 * k) = ((b * 2⁻¹ + c * y) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * y) (2 * k) :=
    L.pow.defined_of_eq_add_int k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨h1, h7⟩, ?_, hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests_holds_real : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.HoldsForAllExponents .real := rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests_holds_of_laws InterpretationLaws.real

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests_holds_complex : rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithoutSquareSelectionTests_holds_of_laws InterpretationLaws.complex

/-- Keep the printed signed factor; only its negative chart requires an integral order. -/
def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign : CalculusRule := { rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewriting with
  id := "integration.rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign"
  legacyId := some "rubi:9 Miscellaneous/9.1 Integrand simplification rules:27"
  conditions := writtenSquareConditions (.var "u") }

def rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign.heads rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign .real := by
  refine ⟨by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign.heads, AllHeadsHaveMeaning, Heads.differByPositiveReal], fun E hE => ?_⟩
  exact real_written_square_reduction E
    (hE Heads.differByPositiveReal (by simp [rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign.heads]) _ rfl) false (.var "u")

/-- At `a=c=1`, `b=n=2`, `n2=4`, and `p=1/4`, the signed factor is positive on every source chart. -/
theorem rubi09_01Version4_16Rule027FunctionTimesTrinomialPowerRewritingWithWrittenSquareSign_instance_real (x : ℝ) :
    PowerExtension.real.powDefined ((1 + x ^ 2) ^ 2 / 1) (1 / 4) ∧
      PowerExtension.real.powDefined (1 + x ^ 2) (2 * (1 / 4)) := by
  have hx : 0 < 1 + x ^ 2 := by positivity
  have hp : PowerExtension.real.powDefined ((1 + x ^ 2) ^ 2 / 1) (1 / 4) :=
    .inl (by positivity)
  exact ⟨hp, ((real_written_square_factor_iff hp).2 (.inr hx)).2.1⟩

end OSR.Rubi

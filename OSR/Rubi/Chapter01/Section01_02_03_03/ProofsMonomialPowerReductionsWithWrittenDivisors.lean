module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.ReductionFormula
import Mathlib.Data.String.Basic

@[expose] public section

/-! # Reductions in a monomial coordinate with only their written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction with
    id := "integration.rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:18"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:26"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction with
    id := "integration.rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:27"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "n") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.conditions
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.body
      rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.result rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, hd, he2, hn0, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have he : e ≠ 0 := fun h => he2 (by simp [h])
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have he2' : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
      (hΦ.const_mul ((n * (q + 1) * d * e ^ 2)⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  rw [(double_and_negative_power_values K combine hn1).2.2.1, K.pow_add_one q hD0]
  generalize P.pow (d + e * P.pow t n) q = W
  generalize P.pow t n = y at *
  generalize hz : d + e * y = z at hD0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_real : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

private theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors_holds_off_all_cuts

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hr, hn0, ha, hp⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hN, ⟨-, hN2⟩, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_pow_div hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul ((b * d + -(2 * a * e)) * c)).const_add
    (d * b ^ 2 + -(a * b * e) + -(2 * a * c * d)))).mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * P.pow v n + c * P.pow v (2 * n)) hQi.self_of_nhds
      (((hy.const_mul b).const_add a).add (hy2.const_mul c)))).const_mul
        (-(a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul ((a * n * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = W
  rw [(double_and_negative_power_values K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + b * y + c * y ^ 2 = z at hQ0 ⊢
  generalize hs : b ^ 2 + -(4 * a * c) = s at hr ⊢
  field_simp
  rw [← hz, ← hs]
  ring

theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

private theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts

end

section

set_option linter.unusedSimpArgs false

set_option linter.unusedTactic false

set_option linter.unreachableTactic false

set_option linter.unnecessarySeqFocus false

open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

private theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p, env "n" = n, env
    "n2" = n2 at *
  obtain ⟨rfl, hn0, ha, hp⟩ := hcs
  simp only [K.pow_neg_one] at *
  obtain ⟨hN, hN2, hQ⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hQi := hQ.mono fun x hx => K.defined_add_one hx
  have hy2 : HasDerivAt (fun v => P.pow v (2 * n)) (2 * n * P.pow t (2 * n) / t) t :=
    K.hasDerivAt_pow_div hN2.self_of_nhds
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((((hasDerivAt_id' t).mul ((hy.const_mul (e)).const_add (d))).mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * P.pow v (2 * n)) hQi.self_of_nhds
      ((hy2.const_mul c).const_add a))).const_mul (-(2 * a * n * (p + 1))⁻¹)).add
    (hΦ.const_mul ((2 * a * n * (p + 1))⁻¹))
  convert h using 1
  · funext v; simp only [Pi.add_apply, Pi.mul_apply]; ring
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hQ0]
  generalize P.pow (a + c * P.pow t (2 * n)) p = W
  rw [(double_and_negative_power_values K combine hn1).2.2.1] at hQ0 ⊢
  generalize P.pow t n = y at *
  generalize hz : a + c * y ^ 2 = z at hQ0 ⊢
  field_simp
  rw [← hz]
  ring

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

private theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction.conditions := by
  norm_num [rubi01_02_03_03Rule014BinomialPowerTimesBinomialReductionWithWrittenDivisors, rubi01_02_03_03Rule014BinomialPowerTimesBinomialReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_03Rule034BinomialTimesTrinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_03Rule035BinomialTimesBinomialPowerReductionWithWrittenDivisors, rubi01_02_03_03Rule035BinomialTimesBinomialPowerReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]


section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Preserve the balance and require only nonzero divisors of the recurrence. -/
def rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors : CalculusRule :=
  { rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:7"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .eq (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 1)) (.int 0),
      .ne (.var "n") (.int 1),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0)] }

private theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.conditions rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.body rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.result rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors, rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, hq1, hn, H4, H5⟩ := hc
  have H3 : n ≠ 0 := by rintro rfl; simpa using hq1
  have hn1 : 2 * n ≠ 0 := by
    rw [show 2 * n = 2 * n by ring]
    exact mul_ne_zero (by norm_num) (H3)
  obtain rfl : p = (-n - 1) / (2 * n) := (eq_div_iff (hn1)).2 (by linear_combination hq1)
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1)) (r := P.pow x n
      * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n * ((-n - 1) / (2 * n) + 1) + -1) (r := P.pow x n
      * (x ^ 2)⁻¹) 1 (-2) H6 rfl
      (by push_cast; field_simp; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp6 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H6 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2, hp6.2] at H9 ⊢
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2 * n)) * (b
      * P.pow x n + c * P.pow x n ^ 2)) 1 1 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp8 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := (-n - 1) / (2
      * n) + 1 + -1) (r := P.pow (b * P.pow x n + c * P.pow x n ^ 2) ((-n - 1) / (2
      * n))) 1 0 H9 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp7.2, hp8.2]
  have hn2 : n - 1 ≠ 0 := sub_ne_zero.mpr hn
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H6)
  have hn3 : b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) ≠ 0 := by
    rw [show b * c * n * ((-n - 1) / (2 * n) + 1) * (P.pow x n * x⁻¹) = ((n - 1) * P.pow x n * b
        * c) / (2 * x) by (generalize P.pow x n = X1 at *; field_simp; ring)]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hn2) ((L.pow_ne H6))) (H4)) (H5))
        (mul_ne_zero (by norm_num) ((L.pow.ne_zero _ _ H6)))
  refine ⟨⟨hp6.1, ⟨H6, hp1.1⟩, hp7.1⟩, ⟨⟨⟨⟨H6, hp1.1⟩, hp7.1⟩, hp2.1, hn3⟩, H5⟩, ?_⟩
  have hx2 : P.pow x n ≠ 0 := (L.pow_ne H6)
  have hn4 : (-n - 1) / (2 * n) + 1 ≠ 0 := by
    rw [show (-n - 1) / (2 * n) + 1 = ((n - 1)) / (2 * n) by (field_simp; ring)]
    exact div_ne_zero (hn2) (mul_ne_zero (by norm_num) (H3))
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) ((-n - 1) / (2 * n)) = X2 at *
  generalize eD1 : (-n - 1) / (2 * n) + 1 = D1 at *
  field_simp
  subst eD1
  field_simp
  ring

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors_holds_real : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors_holds_complex : rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule007BinomialTimesPowerOfXPowerSumReductionWithBalanceAndWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

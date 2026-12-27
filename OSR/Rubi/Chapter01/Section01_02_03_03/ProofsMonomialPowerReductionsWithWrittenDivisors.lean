module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules022To038WithPowersOfBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.LinearCombination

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

end OSR.Rubi

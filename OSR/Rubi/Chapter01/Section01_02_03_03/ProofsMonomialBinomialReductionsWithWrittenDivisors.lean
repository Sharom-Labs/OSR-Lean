module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_03.StatedRules001To021WithPowersOfBinomial
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.TrinomialToolkit
import OSR.IntegrationFindings
import OSR.Toolkit.ReductionFormula

@[expose] public section

/-! # Reductions in a monomial coordinate with only their written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus

/-- The formula without the original selection tests. -/
def rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction with
    id := "integration.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:9"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.app2 .add (.app2 .mul (.var "n") (.app2 .add (.app2 .mul (.int 2) (.var "p")) (.int 1))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The formula without the original selection tests. -/
def rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors : CalculusRule :=
  { OSR.Rubi.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction with
    id := "integration.rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.3 (d+e x^n)^q (a+b x^n+c x^(2 n))^p:17"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "q") (.int 1)) (.int 0)] }

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.result OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.integrals := by
  refine L.reduction_holds (derivative% OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm, rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "n" = n, env "b" = b, env "c" = c, env "n2" = n2,
      env "p" = p at *
  obtain ⟨rfl, H1, H7⟩ := hc
  obtain ⟨H8, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := -1 * n + 1) (r := (P.pow x n)⁻¹ * x) (-1) 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.shift (v := x) (e := -1 * n + 1 + -1) (r := (P.pow x n)⁻¹) (-1) 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp5 := L.shift (v := x) (e := 2 * n + -1) (r := P.pow x n ^ 2 * x⁻¹) 2 (-1) H8 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2, hp5.2] at H11 ⊢
  have hp6 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p * (b * P.pow x n + c * P.pow x n ^ 2)) 1 1 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp7 := L.shift (v := b * P.pow x n + c * P.pow x n ^ 2) (e := p + 1 + -1) (r := P.pow (b
      * P.pow x n + c * P.pow x n ^ 2) p) 1 0 H11 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp6.2, hp7.2]
  refine ⟨⟨⟨H8, hp1.1⟩, H11⟩, ⟨⟨⟨hp2.1, ⟨H8, hp1.1⟩, hp6.1⟩, mul_ne_zero (H7) (H1)⟩,
      mul_ne_zero (H7) (H1)⟩, ?_⟩
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H8)
  have hx2 : x ≠ 0 := (L.pow.ne_zero _ _ H8)
  generalize P.pow x n = X1 at *
  generalize P.pow (b * X1 + c * X1 ^ 2) p = X2 at *
  generalize eD1 : n * (2 * p + 1) + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_real : OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .real := rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_complex : OSR.Rubi.rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

omit [CharZero 𝕜] in

private theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.conditions
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.body
      rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.result rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "q" = q, env
    "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hd, he, hn0, hq⟩ := hcs
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hN, hD⟩, -, hN2⟩ := hF
  have hn1 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hn1
  have hy : HasDerivAt (fun v => P.pow v n) (n * P.pow t n / t) t := K.hasDerivAt_pow_div hn1
  have hD0 := K.ne_zero _ _ hD.self_of_nhds
  have hDi := hD.mono fun x hx => K.defined_add_one hx
  have he2 : e ^ 2 ≠ 0 := pow_ne_zero 2 he
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := (((hasDerivAt_id' t).mul (K.hasDerivAt_comp_div (f := fun v => d + e * P.pow v n)
    hDi.self_of_nhds
    ((hy.const_mul e).const_add d))).const_mul
    (-((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d * e ^ 2 * n * (q + 1))⁻¹))).add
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

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real real_defined_and_pow_add_mul_int

private theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_off_all_cuts : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex complex_defined_and_pow_add_mul_int

theorem rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors_holds_off_all_cuts

end

open OSR.FractionalPower OSR.Toolkit

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "n" ∨ key = "n2" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction.conditions := by
  norm_num [rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReductionWithWrittenDivisors, rubi01_02_03_03Rule009BinomialTimesPowerOfXPowerSumReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

/-- A defined input outside the original selection conditions. -/
example :
    let env : String → ℝ := fun key => if key = "q" then 0 else if key = "n2" then 2 else 1
    AllConditionsHold .real .real env rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction.conditions := by
  norm_num [rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReductionWithWrittenDivisors, rubi01_02_03_03Rule013BinomialPowerTimesTrinomialReduction,
    AllConditionsHold, ConditionHolds, TermIsDefined, exprValue, FieldInterpretation.real,
    PowerExtension.real, Real.rpow_natCast, String.reduceEq, List.cons_append, List.nil_append]

end OSR.Rubi

module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.Lemmas.ProvenanceOfExpansions
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules065To066OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.ProofsRules067To068OfXPowerAndBinomialByExpansion
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Stated.Common
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerLiterals -- shake: keep (Lean needs it here; no declaration says why)
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Weighted quotient expansions with written divisors -/

noncomputable section
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The expansion with the exponent relation and the guards needed for its written divisors. -/
def rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:61"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "d") (.int 0)] }

private theorem rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.body
      rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.result rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, hd⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, ⟨-, hN2⟩, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (2 * N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  have hfM := K.int_defined f (2 * N) hf
  have hG0 : f ^ (2 * N) ≠ 0 := zpow_ne_zero _ hf
  push_cast at hXi hQi hfM
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d ^ 2)⁻¹)).add
    (h2.const_mul ((c * d ^ 2 + -(b * d * e) + a * e ^ 2) * (d ^ 2 * f ^ (2 * N))⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow (2 * N) hX0 (show m + 2 * (N : 𝕜) = m + ((2 * N : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  have hFF : f ^ (2 * N) = (f ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ N + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT, hFF] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + b * T + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"] []
    (rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex)
    (by decide)

/-- A defined input outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "n" ∨ key = "n2" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_02_03_04Rule065XPowerTimesTrinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨0, by norm_num⟩

/-- The expansion with the exponent relation and the guards needed for its written divisors. -/
def rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate with
    id := "integration.rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:64"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

private theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body
      rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.result rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" = m, env
    "p" = p, env "n" = n, env "n2" = n2 at *
  obtain ⟨rfl, hn, hd, he⟩ := hcs
  obtain ⟨N, hn⟩ := hn
  obtain rfl := (I.toInt?_eq _ _).1 hn
  have e2 (x : 𝕜) : P.pow x (2 * (N : 𝕜)) = x ^ (2 * N) := by exact_mod_cast K.pow_int x (2 * N)
  simp only [e2, K.pow_int, K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hX, hN2, hQ⟩, hN, hE⟩ := hF
  have hX1 := hX.self_of_nhds; have hQ1 := hQ.self_of_nhds
  have hX0 := K.ne_zero _ _ hX1; have hQ0 := K.ne_zero _ _ hQ1
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hfN := K.int_defined f N hf
  have hT0 : t ^ N ≠ 0 := zpow_ne_zero N ht
  have hF0 : f ^ N ≠ 0 := zpow_ne_zero N hf
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXi := hX.mono fun x hx => K.defined_add_int (N) hx
  have hQi := hQ.mono fun x hx => K.defined_add_int (-1) hx
  push_cast at hXi hQi
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul ((d * e)⁻¹)).add
    (h2.const_mul ((-(a * e ^ 2) + -(c * d ^ 2)) * (d * e * f ^ N)⁻¹)) using 1
  rw [K.pow_eq_pow_mul_zpow N hX0 (show m + (N : 𝕜) = m + (N : 𝕜) from rfl),
    K.pow_eq_pow_mul_zpow (-1) hQ0 (show p + -1 = p + ((-1 : ℤ) : 𝕜) by push_cast; ring)]
  have hTT : t ^ (2 * N) = (t ^ N) ^ 2 := by rw [mul_comm, zpow_mul]; exact zpow_ofNat _ 2
  generalize P.pow (f * t) m = U, P.pow (a + c * t ^ (2 * N)) p = W
  simp only [zpow_neg, zpow_one, mul_zpow, hTT] at hQ0 ⊢
  generalize t ^ N = T, f ^ N = F at *
  generalize hq : a + c * T ^ 2 = q at hQ0 ⊢
  field_simp
  rw [← hq]
  ring

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_real : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2", "p"] []
    (rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex)
    (by decide)

/-- A defined input outside the original positive-order chart. -/
example :
    let env : String → ℝ := fun key => if key = "m" ∨ key = "n" ∨ key = "n2" ∨ key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate.conditions := by
  norm_num [rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_02_03_04Rule068XPowerTimesBinomialPowerOverBinomialExpansionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_natCast, String.reduceEq]
  all_goals exact ⟨0, by norm_num⟩

end OSR.Rubi

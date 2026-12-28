module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_02.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule022XPowerOverTrinomialReduction

@[expose] public section

/-! # Scaled reciprocal trinomial reduction with written divisors -/

noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The recurrence retains only the exponent balance, integrality, and written divisors. -/
def rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule022XPowerOverTrinomialReduction with
    id := "integration.rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:18"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)) (.int 0)] }

private theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.conditions
      rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.body
      rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.result rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors, rubi01_02_03_02Rule022XPowerOverTrinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, ⟨k, hk⟩, hc, hm⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have e1 : m + -(2 * (k : 𝕜)) = m + ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  have e2 : m + ((-(2 * k) : ℤ) : 𝕜) + 1 = m + ((-(2 * k) + 1 : ℤ) : 𝕜) := by push_cast; ring
  have e3 : 2 * (k : 𝕜) + -1 = ((2 * k + -1 : ℤ) : 𝕜) := by push_cast; ring
  have e4 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXi := hX.mono fun x h => K.shift_defined (d * x) m (-(2 * k)) h
  have hXj := hX.mono fun x h => e2 ▸ K.shift_defined (d * x) m (-(2 * k) + 1) h
  simp only [e1] at *
  refine ⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 => ⟨⟨⟨⟨e3 ▸ K.int_defined d _ hd, hXj⟩,
    Or.inl ⟨hc, hm⟩⟩, e4 ▸ K.int_defined d _ hd, Or.inl hc⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXj.self_of_nhds).const_mul _).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_int _ _ _ hX0]
  rw [hx2] at hT0 ⊢
  rw [e3, e4]
  simp only [K.pow_int] at *
  have h5 : (d * t) ^ (-(2 * k)) * d ^ (2 * k) * (t ^ k) ^ 2 = 1 := by
    rw [zpow_neg, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    have := zpow_ne_zero (2 * k) hd
    have := zpow_ne_zero (2 * k) ht
    push_cast
    field_simp
  rw [zpow_add₀ hd, zpow_neg_one]
  generalize (d * t) ^ (-(2 * k)) = Z at *
  generalize d ^ (2 * k) = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize m + ((-(2 * k) : ℤ) : 𝕜) + 1 = s at *
  trans X * (Z * D * Y ^ 2) * (a + b * Y + c * Y ^ 2)⁻¹
  · generalize hz : a + b * Y + c * Y ^ 2 = z at *
    field_simp
    subst hz
    ring
  · rw [h5, mul_one]

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"] [("d", [([], 1)])]
    (rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast) (by decide)

/-- A defined instance with a negative monomial order and zero outer order. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "p" ∨ key = "m" then 0 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule022XPowerOverTrinomialReduction.conditions := by
  norm_num [rubi01_02_03_02Rule022XPowerOverTrinomialReductionWithWrittenDivisors, rubi01_02_03_02Rule022XPowerOverTrinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  all_goals exact ⟨-1, by norm_num⟩

end OSR.Rubi

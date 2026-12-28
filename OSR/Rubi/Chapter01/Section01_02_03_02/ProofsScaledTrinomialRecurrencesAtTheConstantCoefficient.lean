module
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRule017XPowerTimesTrinomialPowerReduction
public import OSR.Rubi.Chapter01.Section01_02_03_02.ProofsRules019To020OfXPowerByReduction
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.Algebraic
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section

/-! # Scaled trinomial recurrences at the constant coefficient -/

noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- Retain the exponent balance and the guards for the written divisors. -/
def rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction with
    id := "integration.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)] }

private theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions
      rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body
      rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.result rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, ha, hn, hp, hD⟩ := hcs
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX, ⟨hN, hN2⟩, hTi⟩, hN⟩, fun Φ h1 => ⟨⟨⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hTi⟩,
    Or.inl ⟨⟨⟨⟨ha, hd⟩, hn⟩, hp⟩, hD⟩⟩, Or.inl ⟨⟨⟨ha, hn⟩, hp⟩, hD⟩⟩, ?_⟩⟩
  refine ((((((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul (((K.hasDerivAt_pow_div hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one m hX0, K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_real : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast)

/-- The source at x = 1 is defined at a negative degree. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction.conditions := by
  norm_num [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- Retain the exponent balance and the guards for the written divisors. -/
def rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:13"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.var "p") (.int 1)) (.int 0),
    .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)] }

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors_holds_real : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_real

theorem rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionWithWrittenDivisors_holds_complex

/-- The source at x = 1 is defined at a negative degree. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate.conditions := by
  norm_num [rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerateWithWrittenDivisors, rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReductionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

/-- Retain the exponent balance and the guards for the written divisors. -/
def rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule020XPowerOverTrinomialReduction with
    id := "integration.rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .int (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

private theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.conditions
      rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.body
      rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.result rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors, rubi01_02_03_02Rule020XPowerOverTrinomialReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, ha, ⟨k, hk⟩, hm⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hXi := hX.mono fun x h => K.defined_add_one h
  have hT0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨⟨hX.mono fun x h => K.shift_defined _ _ k h, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 =>
    ⟨⟨⟨hXi, Or.inl ⟨⟨ha, hd⟩, hm⟩⟩, K.int_defined d k hd, Or.inl ⟨ha, ?_⟩⟩, ?_⟩⟩
  · rw [K.pow_int]
    exact zpow_ne_zero k hd
  refine (((K.hasDerivAt_const_mul_pow_div hXi.self_of_nhds).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one m hX0, K.pow_add_int _ _ k hX0]
  rw [hx2] at hT0 ⊢
  simp only [K.pow_int] at *
  rw [mul_zpow]
  have hD := zpow_ne_zero k hd
  generalize d ^ k = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  field_simp
  subst hz
  ring

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_real : rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"] [("d", [([], 1)])]
    (rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast) (by decide)

/-- The source at x = 1 is defined at a negative degree. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else if key = "p" then -1 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReduction.conditions := by
  norm_num [rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors, rubi01_02_03_02Rule020XPowerOverTrinomialReduction, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(-1 : ℤ), by norm_num⟩

/-- Retain the exponent balance and the guards for the written divisors. -/
def rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate with
    id := "integration.rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:16"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "a") (.int 0),
    .int (.var "n"),
    .ne (.app2 .add (.var "m") (.int 1)) (.int 0)] }

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors_holds_real : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_real

theorem rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_02_03_02Rule020XPowerOverTrinomialReductionWithWrittenDivisors_holds_complex

/-- The source at x = 1 is defined at a negative degree. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2 else if key = "p" then -1 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate.conditions := by
  norm_num [rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerateWithWrittenDivisors, rubi01_02_03_02Rule020XPowerOverTrinomialReductionNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(-1 : ℤ), by norm_num⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules025To034
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters

@[expose] public section

/-! # Scaled reciprocal trinomial split at two distinct poles -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split at the distinct poles without degree or order selectors. -/
def rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:35"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .int (.var "n"),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.conditions rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.body rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.result rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff,
    OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, ⟨k1, rfl⟩, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H7)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H8)
      (by ring) (rfl)
  have hz1 : x ^ (2 * k1) = (x ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) 2 0 (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := x) (e := 2 * (k1 : 𝕜)) (r := (x ^ k1) ^ 2) (2
      * k1) (L.pow.ne_zero _ _ H9)
      (by push_cast; ring) (hz1)
  have hp3 := L.pow_eq_of_zpow_eq (v := d) (e := (k1 : 𝕜)) (r := d ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz2 : d ^ (-k1) = (d ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz3 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H8) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (d * x) ^ (-k1) = (d ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show d * x = d * x by ring, mul_zpow, hz2, hz3]
  have hp4 := L.shift (v := d * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (d * x) m * ((d ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H7 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H10 ⊢
  have hn1 : (x ^ k1) ^ 2 * c + x ^ k1 * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) ≠ 0 := by
    rw [show 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1 * b + a) = 4 * c * ((x ^ k1) ^ 2 * c + x ^ k1
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  have hn3 : 2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * x ^ k1 * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * x ^ k1 = (1 / 2) * (2
        * x ^ k1 * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨hp4.1, ⟨Hr, hp1.1⟩, hn4⟩, hp4.1, ⟨Hr,
      hp1.1⟩, hn6⟩, ⟨⟨hp3.1, Hr, (L.root_ne_zero Hr H1)⟩,
      hp3.1, Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : d ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H8))
  have hx3 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize d ^ k1 = X3 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X4 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X4 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + X4 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + -1 * X4 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X4 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_real : rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("d", [([], 1)]), ("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    (rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A negative degree and zero outer order still give a defined source. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "m" then 0 else if key = "b" then 3 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients.conditions := by
  norm_num [rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors, rubi01_02_03_02Rule025XPowerOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨⟨(-1 : ℤ), by norm_num⟩, (intValue?_eq_some_iff _ _).2 (by norm_num)⟩

/-- Split at the distinct poles without degree or order selectors. -/
def rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors : CalculusRule :=
  { rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients with
    id := "integration.rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:36"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
    .ne (.var "c") (.int 0),
    .ne (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int 0)] }

private theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.conditions rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.body rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.result rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero] at hc hF ⊢
  generalize env "d" = d, env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "c" = c,
      env "n2" = n2 at *
  obtain ⟨rfl, H6, Hr, Hz⟩ := hc
  have H1 : b ^ 2 + -1 * 4 * a * c ≠ 0 := fun h =>
    Hz (pow_eq_zero_iff two_ne_zero |>.1 (by rw [L.root_sq _ Hr, h]))
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hs : P.pow x (2 * n) = P.pow x n ^ 2 := by
    simpa [mul_comm, zpow_ofNat] using (L.alg.mul_int x n 2 H8).2
  rw [hs] at H10 ⊢
  have hn1 : (P.pow x n) ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n * b + a) ≠ 0 := by
    rw [show 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n * b + a) = 4 * c * ((P.pow x n) ^ 2 * c + P.pow x n
        * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H6)) (hn1)
  have hn3 : 2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn4 : b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn3)
  have hn5 : 2 * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow x n * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2) * h + 1
        * L.root_sq _ Hr)
  have hn6 : b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n ≠ 0 := by
    rw [show b * 2⁻¹ + I.root (b ^ 2 + -1 * 4 * a * c) 2 * 2⁻¹ + c * P.pow x n = (1 / 2) * (2
        * P.pow x n * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2) by ring]
    exact mul_ne_zero (by norm_num) (hn5)
  refine ⟨⟨⟨H7, ⟨Hr, H8⟩, hn4⟩, H7, ⟨Hr, H8⟩,
      hn6⟩, ⟨⟨Hr, (L.root_ne_zero Hr H1)⟩,
      Hr, (L.root_ne_zero Hr H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero Hr H1)
  have hs1 := L.root_sq _ Hr
  generalize P.pow (d * x) m = X1 at *
  generalize P.pow x n = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b * 2⁻¹ + -1 * X3 * 2⁻¹ + c * X2 = D1 at *
  generalize eD2 : b * 2⁻¹ + X3 * 2⁻¹ + c * X2 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X2 + c * X2 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_real : rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_complex : rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.HoldsForAllExponents .complex :=
  holdsForAllExponents_of_rotated ["m", "n", "n2"]
    [("a", [([], 2)]), ("b", [([], 2)]), ("c", [([], 2)])]
    (rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors_holds_of_laws InterpretationLaws.complex) (by decide)

/-- A negative degree and zero outer order still give a defined source. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "n2" then -2
      else if key = "m" then 0 else if key = "b" then 3 else 1
    AllConditionsHold .real .real env rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients.conditions := by
  norm_num [rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficientsWithWrittenDivisors, rubi01_02_03_02Rule026XPowerOverTrinomialExpansionAnyCoefficients, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact (intValue?_eq_some_iff _ _).2 (by norm_num)

end OSR.Rubi

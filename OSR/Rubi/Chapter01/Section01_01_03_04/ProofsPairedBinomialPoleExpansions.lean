module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Paired binomial expansions with written divisors -/

noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion with
    id := "integration.rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:44"
    conditions := [.ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0),
    .int (.var "n")] }

private theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (al : PowerAlgebraLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.conditions
      rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.body rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.result
      rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors, rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "n" = n at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hba, hbb, hbc⟩ := hF
  obtain ⟨hn1, hi1⟩ := hcs
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbi : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) n :=
    hba.mono fun x h => K.defined_of_toInt?_of_ne_zero (K.ne_zero _ _ h) hi1
  have hbi0 := hba0
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (e * x) (m + (-n)) :=
    (hba.and hbi).mono fun x ⟨h, h2⟩ => (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) h h2
      (by push_cast; ring)).1
  have hmi : (∃ k : ℤ, n = k) ∨ I.lt 0 e :=
    Or.inl <| Exists.imp (fun k hk => (I.toInt?_eq _ _).1 hk) hi1
  obtain ⟨hme, hmp⟩ := al.mul_base e t n hmi hbi.self_of_nhds hbb.self_of_nhds
  have hme0 := K.ne_zero _ _ hme
  have hmew := al.ne_zero _ _ hme
  have hdi1 : ∀ᶠ x in 𝓝 t, ¬a + b * P.pow x (n) = 0 ∨ P.powDefined (a + b * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  have hdi2 : ∀ᶠ x in 𝓝 t, ¬c + d * P.pow x (n) = 0 ∨ P.powDefined (c + d * P.pow x n) (-1) := by
    filter_upwards [hba, hbb, hbc, hbi] with x hba hbb hbc hbi
    have hba0 := K.ne_zero _ _ hba
    have hbb0 := K.ne_zero _ _ hbb
    have hbc0 := hbc.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
    have hbi0 := K.ne_zero _ _ hbi
    have hbbw := al.ne_zero _ _ hbb
    exact Or.inl (by grind)
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((h1.const_mul _).fun_neg).fun_add (h2.const_mul _)).congr_deriv ?_
  have hbaw := al.ne_zero _ _ hba.self_of_nhds
  have hbiw := al.ne_zero _ _ hbi.self_of_nhds
  have hp1 : P.pow (e * t) (m + (-n)) = P.pow (e * t) m * (P.pow (e * t) n)⁻¹ := by
    have h := (PowerAlgebraLaws.pow_eq_pow_mul_pow_mul_zpow K al (1) (-1) (0) (m + (-n)) hba.self_of_nhds hbi.self_of_nhds
      (by push_cast; ring)).2
    rw [h]
    simp only [zpow_neg, zpow_ofNat, mul_one, pow_one, pow_zero]
  simp only [hp1]
  simp only [hmp]
  clear hba hbb hbc hbi hd1 h1 h2 hp1
  generalize P.pow (e * t) (m + (-n)) = W1 at *
  generalize P.pow (e * t) m = W2 at *
  generalize P.pow t n = W3 at *
  generalize P.pow e n = W4 at *
  have hba_e : e ≠ 0 := by
    rintro rfl
    simp at hba0
  have hba_t : t ≠ 0 := by
    rintro rfl
    simp at hba0
  generalize hz4 : a + b * W3 = z4 at *
  generalize hz5 : c + d * W3 = z5 at *
  generalize hw1 : b * c + -(a * d) = w1 at *
  field_simp
  subst hw1 hz4 hz5
  grind

theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "b" then 2 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion.conditions := by
  norm_num [rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansionWithWrittenDivisors, rubi01_01_03_04Rule041XPowerOverTwoBinomialsExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(-1 : ℤ), by norm_num⟩

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:46"
    conditions := [.int (.var "n"),
    .ne (.var "b") (.int 0)] }

private theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.result rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one, Int.cast_ofNat,
    Int.cast_zero] at hc hF ⊢
  generalize env "e" = e, env "m" = m, env "c" = c, env "d" = d, env "n" = n, env "q" = q,
      env "a" = a, env "b" = b at *
  obtain ⟨⟨k1, rfl⟩, H8⟩ := hc
  obtain ⟨⟨H9, H10, H11⟩, H12, H13⟩ := hF
  have H2 := left_ne_zero_of_mul (L.pow.ne_zero _ _ H9)
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H12)
      (by ring) (rfl)
  have hp2 := L.pow_eq_of_zpow_eq (v := e) (e := (k1 : 𝕜)) (r := e ^ k1) k1 (H2)
      (by ring) (rfl)
  have hz1 : e ^ (-k1) = (e ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) H2 (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hz2 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H10) (-1) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hb1 : (e * x) ^ (-k1) = (e ^ k1)⁻¹ * (x ^ k1)⁻¹ := by
    rw [show e * x = e * x by ring, mul_zpow, hz1, hz2]
  have hp3 := L.shift (v := e * x) (e := m + -1 * (k1 : 𝕜)) (r := P.pow (e * x) m * ((e ^ k1)⁻¹
      * (x ^ k1)⁻¹)) 1 (-k1) H9 rfl
      (by push_cast; ring) (by rw [hb1]; simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2] at H11 H13 ⊢
  refine ⟨⟨⟨hp3.1, hp1.1, H11⟩, ⟨hp3.1, hp1.1, H11⟩, hp1.1, H13⟩, ⟨⟨hp2.1, H8⟩, hp2.1, H8⟩, ?_⟩
  have hx1 : e ^ k1 ≠ 0 := (zpow_ne_zero k1 H2)
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H10))
  generalize P.pow (e * x) m = X1 at *
  generalize x ^ k1 = X2 at *
  generalize e ^ k1 = X3 at *
  generalize P.pow (c + d * X2) q = X4 at *
  generalize eD1 : a + b * X2 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "n" then -1 else if key = "q" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion.conditions := by
  norm_num [rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_01_03_04Rule043XPowerTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]
  exact ⟨(-1 : ℤ), by norm_num⟩

/-- Retain the hypotheses needed for the written coefficients and power shifts. -/
def rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors : CalculusRule :=
  { rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion with
    id := "integration.rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:47"
    conditions := [.ne (.var "d") (.int 0)] }

private theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.result rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT,
    forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d at *
  have H5 := hc
  obtain ⟨⟨H6, H7⟩, H8, H9⟩ := hF
  have hp2 := L.shift (v := a + b * P.pow x n) (e := p + -1 * 1) (r := P.pow (a + b * P.pow x n) p
      * (a + b * P.pow x n)⁻¹) 1 (-1) H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp2.2]
  refine ⟨⟨⟨H8, hp2.1⟩, ⟨H8, hp2.1⟩, H8, H9⟩, ⟨H5, H5⟩, ?_⟩
  have hx1 : a + b * P.pow x n ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize P.pow x n = X1 at *
  generalize P.pow (a + b * X1) p = X2 at *
  generalize eD1 : a + b * X1 = D1 at *
  generalize eD2 : c + d * X1 = D2 at *
  field_simp
  subst eD1 eD2
  ring

theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_real : rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_complex : rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors_holds_of_laws InterpretationLaws.complex)

/-- A defined source with the written divisors outside the former selection range. -/
example :
    let env : String → ℝ := fun key => if key = "p" then 0 else 1
    AllConditionsHold .real .real env rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.conditions ∧
      TermIsDefined .real .real env rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors.body ∧
      ¬ AllConditionsHold .real .real env rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion.conditions := by
  norm_num [rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansionWithWrittenDivisors, rubi01_01_03_04Rule044XTimesBinomialPowerOverBinomialExpansion, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Real.rpow_intCast, String.reduceEq]

end OSR.Rubi

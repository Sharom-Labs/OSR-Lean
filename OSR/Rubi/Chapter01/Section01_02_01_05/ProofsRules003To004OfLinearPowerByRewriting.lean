module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules001To027WithPowersOfQuadratic
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule007LinearPowerTimesTwoQuadraticPowersRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule008LinearPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule009LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule010LinearPowerTimesTwoQuadraticBinomialPowersRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule019XPowerTimesTwoQuadraticPowersRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule020XPowerTimesQuadraticBinomialPowerTimesQuadraticPowerRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule027QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule032TwoQuadraticPowersTimesLinearReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRule033QuadraticBinomialPowerTimesQuadraticPowerTimesLinearReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules001To004OfLinearPowerByRewriting -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules024To026OfLinear -- shake: keep (proof discovery)
import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsRules028To031OfLinearByReduction -- shake: keep (proof discovery)
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.5: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.conditions rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.body rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.result rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "p")) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting]))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting]))
  simp only [rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hq hp h0 hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "g" = g, env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    field_simp; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * x ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * x) (2 * k) = ((b * 2⁻¹ + c * x) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * x) (2 * k) :=
    L.pow.defined_of_eq_add_int k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨⟨h1, h7⟩, h3⟩, ?_,
      hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_real : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .real := rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_complex : rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule003LinearPowerTimesTwoQuadraticPowersRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.conditions rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.body rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.result rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.integrals := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul
      (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by
      simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting]))
  have hp := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.int (.var "p")) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting]))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting]))
  simp only [rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hq hp h0 hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "f" = f, env "g" = g,
      env "h" = h, env "m" = m, env "p" = p, env "q" = q at *
  obtain ⟨k, rfl⟩ := hp
  obtain ⟨⟨h1, h2⟩, h3⟩ := hF
  have e : a + b * x + c * x ^ 2 = c⁻¹ * (b * 2⁻¹ + c * x) ^ 2 := by
    field_simp; linear_combination -hq
  have h4 := L.pow.ne_zero _ _ h2
  rw [e] at h4
  have h5 : b * 2⁻¹ + c * x ≠ 0 := fun h => h4 (by rw [h]; simp)
  have h6 : P.pow (b * 2⁻¹ + c * x) (2 * k) = ((b * 2⁻¹ + c * x) ^ 2) ^ k := by
    rw [show (2 : 𝕜) * k = ((2 * k : ℤ) : 𝕜) by push_cast; rfl, L.pow.pow_int, zpow_mul]; norm_cast
  have h7 : P.powDefined (b * 2⁻¹ + c * x) (2 * k) :=
    L.pow.defined_of_eq_add_int k (L.pow.int_defined _ k h5) (by ring)
  have h8 := zpow_ne_zero k h0
  refine ⟨⟨L.pow.int_defined _ k h0, by rwa [L.pow.pow_int]⟩, ⟨⟨h1, h7⟩, h3⟩, ?_,
      hasDerivAt_const _ _⟩
  rw [e, h6, L.pow.pow_int, L.pow.pow_int, mul_zpow, inv_zpow]
  field_simp

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_real : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .real := rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_complex : rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_05Rule004LinearPowerTimesQuadraticPowerTimesQuadraticBinomialPowerRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi

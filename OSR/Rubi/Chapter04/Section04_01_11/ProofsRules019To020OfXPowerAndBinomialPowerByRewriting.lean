module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_11.StatedRules001To022
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRule013XPowerTimesBinomialPowerTimesSinReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRule014XPowerTimesBinomialPowerTimesCosReduction -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRules001To003OfBinomialPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRules004To006OfBinomialPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRules007To012OfBinomialPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRules015To017OfXPowerAndBinomialPower -- shake: keep (proof discovery)
import OSR.Rubi.Chapter04.Section04_01_11.ProofsRules018To022OfXPowerAndBinomialPower -- shake: keep (proof discovery)

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.11: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.conditions rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.body rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.result rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_real : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .real := rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_complex : rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_11Rule019XPowerTimesBinomialPowerTimesSinRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.conditions rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.body rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.result rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp [rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
      env "p" = p at *
  obtain ⟨⟨k, rfl⟩, -, ⟨j, rfl⟩, -⟩ := hc
  obtain ⟨h1, -, h2⟩ := hF
  have hx := L.pow.ne_zero _ _ h1
  have h3 := L.pow.ne_zero _ _ h2
  have e1 : (-(j : 𝕜)) = ((-j : ℤ) : 𝕜) := by push_cast; rfl
  have e2 : m + (j : 𝕜) * k = m + ((j * k : ℤ) : 𝕜) := by push_cast; rfl
  simp only [e1, e2, L.pow.pow_int, L.pow.pow_add_int _ _ _ hx] at h3 ⊢
  have hj := zpow_ne_zero j hx
  have e3 : a + b * x ^ j = x ^ j * (b + a * x ^ (-j)) := by rw [zpow_neg]; field_simp; ring
  rw [e3] at h3 ⊢
  refine ⟨⟨L.pow.shift_defined _ _ _ h1, L.pow.int_defined _ _ hx, L.pow.int_defined _ _
      (right_ne_zero_of_mul h3)⟩, ?_⟩
  rw [mul_zpow, zpow_mul]
  exact .inl (by ring)

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_real : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .real := rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws InterpretationLaws.real

theorem rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_complex : rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi04_01_11Rule020XPowerTimesBinomialPowerTimesCosRewriting_holds_of_laws InterpretationLaws.complex

end OSR.Rubi

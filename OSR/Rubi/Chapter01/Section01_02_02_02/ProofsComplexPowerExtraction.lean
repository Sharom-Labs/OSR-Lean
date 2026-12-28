module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule018XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule019XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule022XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule023XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule024XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRule025XPowerTimesQuarticTrinomialPowerReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules001To004OfXPowerAndQuarticPower -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules005To007OfXPowerAndQuarticPowerByReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules008To009OfXPowerAndQuarticPowerByReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules010To012OfXPowerAndQuarticPowerByReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules014To016OfQuarticTrinomialPower -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules020To021OfXPowerAndQuarticTrinomialPowerByReduction -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsVersion4_16Rules008To014OfXPowerAndQuarticTrinomialPower -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- Instance: `b = c = d = m = p = 1`, at `x = 1`. -/
theorem rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting_holds_complex :
    rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  show rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy.HoldsOffAllCuts .complex
  let P := PowerExtension.complex
  let L := InterpretationLaws.complex
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_02_02Rule001XPowerTimesQuarticPowerRewritingCopy, assignmentWithIntegrals, AllIntegrandsDefined] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "p" = p at hc hF ⊢
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, p = k := by assumption
  obtain ⟨hm, hp⟩ := hF
  have hdxt := L.pow.ne_zero _ _ hm
  have d0 := left_ne_zero_of_mul hdxt
  have t0 := right_ne_zero_of_mul hdxt
  have fac : b * t ^ 2 + c * t ^ 4 = t ^ 2 * (b + c * t ^ 2) := by ring
  have v0 := right_ne_zero_of_mul (fac ▸ L.pow.ne_zero _ _ hp)
  have ek : (2 : ℂ) * (k : ℂ) = ((2 * k : ℤ) : ℂ) := by push_cast; ring
  have em : m + 2 * (k : ℂ) = m + ((2 * k : ℤ) : ℂ) := by rw [ek]
  have dD : P.powDefined d (2 * (k : ℂ)) := ek.symm ▸ L.pow.int_defined d (2 * k) d0
  simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or]

  refine ⟨⟨L.pow.defined_of_eq_add_int (2 * k) hm em, L.pow.int_defined _ k v0⟩,
    ⟨dD, L.alg.ne_zero _ _ dD⟩, ?_⟩
  have eM := L.pow.pow_eq_pow_mul_zpow (2 * k) hdxt em
  rw [eM, ek, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, fac, mul_zpow, mul_zpow,
    ← zpow_natCast t 2, ← zpow_mul]
  field_simp [zpow_ne_zero (2 * k) d0]
  ring

end OSR.Rubi

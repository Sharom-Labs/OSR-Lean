module

public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRule011ForEveryExponent
public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRule012ForEveryExponent
public import OSR.Rubi.Chapter01.Section01_01_01_01.ProofsRule013ForEveryExponent
import OSR.FractionalPower.PrincipalValues.Refutations

/-! # The sign obstruction for three powers of sums over ℂ -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower

/-- At `x = 1 + 2i`, `(x⁴)^(1/2) = 3 − 4i`, but the transformed integrand is `x² = −3 + 4i`.
The constants used by the formula are off the cut; the discrepancy is in the varying powers. -/
theorem rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_not_holds_complex :
    ¬rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.HoldsForAllExponents .complex := by
  intro h
  apply rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt (P := PowerExtension.complex) rfl
  exact h.reduction_at rfl rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample
    (by constants_off_cuts [rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample])
    (rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) _
    (rubi01_01_01_01Rule011FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl)

/-- At `x = 1 + 2i`, `(x⁴)^(1/2) = 3 − 4i`, but the transformed integrand is `x² = −3 + 4i`.
The constants used by the formula are off the cut; the discrepancy is in the varying powers. -/
theorem rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_not_holds_complex :
    ¬rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.HoldsForAllExponents .complex := by
  intro h
  apply rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt (P := PowerExtension.complex) rfl
  exact h.reduction_at rfl rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample
    (by constants_off_cuts [rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample])
    (rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) _
    (rubi01_01_01_01Rule012FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl)

/-- At `x = 1 + 2i`, `(x⁴)^(1/2) = 3 − 4i`, but the transformed integrand is `x² = −3 + 4i`.
The constants used by the formula are off the cut; the discrepancy is in the varying powers. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_not_holds_complex :
    ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.HoldsForAllExponents .complex := by
  intro h
  apply rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt (P := PowerExtension.complex) rfl
  exact h.reduction_at rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample
    (by constants_off_cuts [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample])
    (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) _
    (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl)

end OSR.Rubi

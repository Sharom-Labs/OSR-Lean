module

public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules001To081AndUnreleasedRules070To072AndVersion4_16Rules001To069
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules001To025 -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules002To081AndVersion4_16Rules001To023 -- shake: keep (the layout row also discovers the previous proofs here)
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Instance: `a = b = c = e = f = m = n = 1`, `d = -1`, `p = 1/2`, at `x = 0`. -/
theorem rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting_holds_complex :
    rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.complex_of_stronger_conditions
    (r := rubi01_01_01_03Rule001ThreeLinearPowersRewriting) (s := rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting) rfl []
  · simp [rubi01_01_01_03Rule001ThreeLinearPowersRewriting,
      rubi01_01_01_03Version4_16Rule001ThreeLinearPowersRewriting]
  · simp
  · exact rubi01_01_01_03Rule001ThreeLinearPowersRewriting_holds_complex

end OSR.Rubi

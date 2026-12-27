module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_03.StatedRules002To017
public import OSR.Toolkit.RealPairedAffinePowers

@[expose] public section
noncomputable section

/-! # Real quadratic rewrite for paired affine powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit

/-- Pair the shared power using the real quadratic with the corrected sign. -/
def rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic : CalculusRule :=
  { RealPairedAffinePowers.chart rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting false with id := "integration.rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic" }

def rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads : List HeadSemantics := []

theorem rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic_holds_real :
    rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.HoldsForAllExponentsWithHeads rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads .real :=
  ⟨by simp [rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedAffinePowers.holds E rubi07_01_03Rule016TwoLinearPowersTimesPowerOfLinearInArcsinhRewriting false rfl rfl⟩

end OSR.Rubi

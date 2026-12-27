module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules007To031AndUnreleasedRules028To030
public import OSR.Toolkit.RealPairedAffinePowers

@[expose] public section
noncomputable section

/-! # Real quadratic rewrite for paired affine powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.Toolkit

/-- Pair the shared power using the real quadratic with the corrected sign. -/
def rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic : CalculusRule :=
  { RealPairedAffinePowers.chart rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting true with id := "integration.rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic" }

def rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads : List HeadSemantics := []

theorem rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic_holds_real :
    rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.HoldsForAllExponentsWithHeads rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads .real :=
  ⟨by simp [rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedAffinePowers.holds E rubi07_01_04Rule030XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting true rfl rfl⟩

/-- Pair the shared power using the real quadratic with the corrected sign. -/
def rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic : CalculusRule :=
  { RealPairedAffinePowers.chart rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting true with id := "integration.rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic" }

def rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads : List HeadSemantics := []

theorem rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic_holds_real :
    rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.HoldsForAllExponentsWithHeads rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads .real :=
  ⟨by simp [rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewritingRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealPairedAffinePowers.holds E rubi07_01_04Rule031XPowerTimesTwoLinearPowersTimesPowerOfLinearInArcsinhRewriting true rfl rfl⟩

end OSR.Rubi

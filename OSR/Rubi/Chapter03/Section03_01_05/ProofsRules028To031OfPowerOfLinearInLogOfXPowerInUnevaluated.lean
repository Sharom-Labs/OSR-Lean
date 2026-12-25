module

public import OSR.Rubi.Chapter03.Section03_01_05.StatedRules003To050AndUnreleasedRules042To057
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 3.1.5: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule028PolynomialTimesPowerOfLinearInLogOfXPowerUnevaluated.heads, Heads.isPolynomial], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated.heads rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi03_01_05Rule031FunctionTimesPowerOfLinearInLogOfXPowerUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

end OSR.Rubi

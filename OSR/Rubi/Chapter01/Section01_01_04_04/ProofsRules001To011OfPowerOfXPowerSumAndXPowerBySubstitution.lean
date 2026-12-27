module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_04_04.StatedRules001To011
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSuccSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.4.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule010XPowerTimesPolynomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

theorem rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated.heads rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule011PolynomialTimesPowerOfXPowerSumUnevaluated.heads], fun _ _ => reductionHoldsForAllExponents_self (by decide)⟩

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 9) rfl)))
    fun env hc hn v hv => .mul_right (.mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i :=
    3) rfl)) hn) (.fn _ (.cons .pow_eq_var_of_power_substitution .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.pow_eq_pow_div_of_power_substitution K
    A hv (hc _ (List.mem_of_getElem? (i := 2) rfl)) hn)) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.var
    rfl) (by decide))

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_04_04Rule002XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = x ^ (m + 1)`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_power_succ K A "m" (by decide) (fun _ hc => (K.int_over_succ (hc _
  (List.mem_of_getElem? (i := 3) rfl))).1)
    fun env hc v hv => .mul_right (.mul_of_left_is_factor (fun _ => eval_power_self) (.fn _ (.cons
    (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i := 3) rfl))) trivial rfl)
    .nil))) (.pow (.app2 _ (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_multiple_of_succ_of_ratio_int (K.int_over_succ
    (hc _ (List.mem_of_getElem? (i := 3) rfl))) (hc _ (List.mem_of_getElem? (i := 2) rfl))) trivial
    rfl)) (.app2 _ (.var rfl) (.power_of_succ_power_substitution K A hv (K.int_over_succ (hc _ (List.mem_of_getElem? (i
    := 3) rfl))) trivial rfl))) (.var rfl) (by decide))

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)⟩

theorem rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial], fun E _ =>
    rubi01_01_04_04Rule007XPowerTimesPolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)⟩

end

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.x rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.conditions rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.body rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.result
      rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.integrals rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 3) rfl)).2)
    fun env hc q v y w r => .mul_right (.variable_pow_denominator_sub_one_mul_of_root_substitution K r (.fn _ (.cons (.root_pow K r) .nil))) (.pow
    (.app2 _ (.app2 _ (.var rfl) (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable)) (.app2 _ (.var rfl) (.root_pow K r)))
    (.var rfl) (by decide))

theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

theorem rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads, Heads.isPolynomial, Heads.denominator], fun E hE => rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_01_04_04Rule001PolynomialInXPowerTimesPowerOfXPowerSumSubstitution.heads]) _ rfl)⟩

end

end OSR.Rubi

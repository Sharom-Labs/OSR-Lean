module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRule017AndVersion4_16Rule006
public import OSR.Rubi.Chapter01.Section01_02_02_02.StatedRules001To042AndUnreleasedRules024To027AndVersion4_16Rules001To015
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_02_02_02.ProofsRules014To016OfQuarticTrinomialPower
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Square and denominator-root substitutions of quartic powers

The two rules change the monomial coordinate; the quartic does not introduce
a separate selection test on the new order. For the denominator-root
substitution the written `Denominator[m]` has a meaning only at rational
`m`. The nonzero affine scale `d` is needed for the inverse coordinate in
the residual integrand, independently of that rationality test.

For the square substitution, the written inner monomial uses `(m-1)/2`.
An odd integral `m` makes this half-shift integral, so evaluation at `x²`
loses no sign needed by the original monomial at negative `x`. For example,
at `x=-1` and `m=3` the inner monomial has exponent 1, and multiplication by
the derivative of the square (and the written factor `1/2`) restores the
sign. The same exponent identity gives the complex proof without choosing
an additional square-root branch.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower

/-- The written denominator is for a rational order; the substitution uses a nonzero scale. -/
def rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder : CalculusRule := { rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution with
  id := "integration.rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:22"
  conditions := [.rat (.var "m"),
    .ne (.var "d") (.int 0)] }

def rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads : List HeadSemantics :=
  rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :

      SubstitutionHoldsForAllExponents I P
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.x
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.conditions
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.body
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.result

        rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.integrals
        rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"d", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.pow (.app2 _ (.app2 _ (.var rfl)
    (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))))) (.mul_pow_int_literal_of_scaled_root_substitution_exponent_comm K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl))))) (.var rfl) (by decide))

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder_holds_real :
  CalculusRule.HoldsForAllExponentsWithHeads
  rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads
  rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning,
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads,
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads,
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder_holds_complex :
  CalculusRule.HoldsForAllExponentsWithHeads
  rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads
  rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning,
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads,
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads, Heads.denominator], fun E hE =>
    rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitutionAtRationalOrder.heads,
      rubi01_02_02_02Rule017XPowerTimesQuarticTrinomialPowerSubstitution.heads]) _ rfl)⟩

/-- The printed square substitution uses an odd monomial order; the quartic is untouched. -/
def rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder : CalculusRule := { rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitution with
  id := "integration.rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.2 (d x)^m (a+b x^2+c x^4)^p:5"
  conditions := [.int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int (1)))) (.pow (.int (2)) (.int (-1))))] }

theorem rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder_holds_real :
  rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder.HoldsForAllExponents .real :=
  rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_real

theorem rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder_holds_complex :
  rubi01_02_02_02Version4_16Rule005XPowerTimesQuarticTrinomialPowerSubstitutionAtOddOrder.HoldsForAllExponents .complex :=
  rubi01_02_02_02Rule016XPowerTimesQuarticTrinomialPowerSubstitution_holds_complex

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules003To024
public import OSR.Rubi.Chapter07.Section07_03_02.StatedRules013To022
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.2: rational denominator substitutions for every outer power -/

namespace OSR.Rubi

/-! Rules whose substitution is `y = u ^ (1/k)`, `k` the denominator of an exponent. -/

open OSR OSR.Calculus OSR.FractionalPower

private def inverseWeight (reciprocal : Bool) (z : Expr) : Expr :=
  .pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh
    (if reciprocal then .pow (.app2 .mul (.var "c") z) (.int (-1)) else .app2 .mul (.var "c") z))))
    (.var "p")

private theorem inverseWeight_preserves {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {env : String → 𝕜} {v y : 𝕜}
    {e f : Expr} (reciprocal : Bool) (h : EqualValues I P (Function.update env "x" v) (Function.update env "x" y) e f) :
    EqualValues I P (Function.update env "x" v) (Function.update env "x" y)
      (inverseWeight reciprocal e) (inverseWeight reciprocal f) := by
  cases reciprocal
  · exact .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) h))))
      (.var rfl) (by decide)
  · exact .pow (.app2 _ (.var rfl) (.app2 _ (.var rfl)
      (.app1 _ (.pow (.app2 _ (.var rfl) h) (.int _) (by decide))))) (.var rfl) (by decide)

/-- Change to the root coordinate using just the rational exponent that supplies the denominator. -/
def rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator"
    description := "Use the rational denominator without selecting the other powers by order or integrality"
    conditions := [.rat (.var "m")] }

def rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads

private theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.root_pow K r)
      (inverseWeight_preserves false (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))

theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule013XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

/-- Change to the root coordinate using just the rational exponent that supplies the denominator. -/
def rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator"
    description := "Use the rational denominator without selecting the other powers by order or integrality"
    conditions := [.rat (.var "m")] }

def rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads

private theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.root_pow K r)
      (inverseWeight_preserves true (.any_power_of_root_substitution L r r.evalWithPowers_denominator_mul_variable))

theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule014XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

/-- Change to the root coordinate using just the rational exponent that supplies the denominator. -/
def rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator"
    description := "Use the rational denominator without selecting the other powers by order or integrality"
    conditions := [.rat (.var "n")] }

def rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads

private theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.any_power_of_root_substitution K L r)
      (inverseWeight_preserves false (.root_pow K r))

theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule017XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution.heads]) _ rfl)⟩

/-- Change to the root coordinate using just the rational exponent that supplies the denominator. -/
def rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator : CalculusRule :=
  { rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator"
    description := "Use the rational denominator without selecting the other powers by order or integrality"
    conditions := [.rat (.var "n")] }

def rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads : List HeadSemantics := rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads

private theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.x rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.conditions rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.body rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.result
      rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.integrals rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.any_power_of_root_substitution K L r)
      (inverseWeight_preserves true (.root_pow K r))

theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

theorem rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads, Heads.denominator], fun E hE => rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithRationalDenominator.heads, rubi07_03_02Rule018XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution.heads]) _ rfl)⟩

/-- Substitution of `x^n` when the resulting coordinate power is integral, with arbitrary outer power. -/
def rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower : CalculusRule :=
  { rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower"
    conditions := [.ne (.var "n") (.int 0),
      .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))]
    description := "Use the integral coordinate power without restricting the outer power" }

private theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.x rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.conditions rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.body rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.result
      rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.integrals rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn)
    (inverseWeight_preserves false .pow_eq_var_of_power_substitution)

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower .real :=
  rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule009XPowerTimesPowerOfLinearInArctanhOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex


/-- Substitution of `x^n` when the resulting coordinate power is integral, with arbitrary outer power. -/
def rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower : CalculusRule :=
  { rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitution with
    id := "integration.rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower"
    conditions := [.ne (.var "n") (.int 0),
      .int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))]
    description := "Use the integral coordinate power without restricting the outer power" }

private theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.x rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.conditions rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.body rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.result
      rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.integrals rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 0) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 1) rfl)) hn)
    (inverseWeight_preserves true .pow_eq_var_of_power_substitution)

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower_holds_real : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower .real :=
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower_holds_complex : CalculusRule.HoldsForAllExponents rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower .complex := .of_off_all_cuts (by decide) <|
  rubi07_03_02Rule010XPowerTimesPowerOfLinearInArccothOfXPowerSubstitutionWithIntegralCoordinatePower_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex


end OSR.Rubi

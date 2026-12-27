module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_01_12.StatedRules003To066
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution

/-! # Denominator-root substitutions with only rationality -/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit


/-- Denominator-root substitutions with only rationality. -/
def rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot : CalculusRule := { rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot"
  conditions := [.rat (.var "n")] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.x rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.conditions rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.body rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.result
      rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.integrals rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule007PowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

/-- Denominator-root substitutions with only rationality. -/
def rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot : CalculusRule := { rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot"
  conditions := [.rat (.var "n")] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (_L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.x rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.conditions rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.body rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.result
      rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.integrals rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule008PowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

/-- Recover the original variable from the scaled denominator root before taking its phase power. -/
private theorem unscale_root_variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜}
    {P : PowerExtension I} (K : PowerDerivativeLaws I P) {env : String → 𝕜} {q : ℚ} {v y w : 𝕜}
    (r : IsRootSubstitutionAt I P env "x" (.app2 .mul (.var "e") (.var "x")) "m" q v y w)
    (he : env "e" ≠ 0) :
    EqualValues I P (Function.update env "x" v) (Function.update env "x" y) (.var "x")
      (.app2 .mul (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [.var "m"])))
        (.pow (.var "e") (.int (-1)))) := by
  intro _
  obtain ⟨hd, hden⟩ := r.den y
  obtain ⟨d, h⟩ := r.pow_of_integer_exponent K q.den hd (by simpa using hden)
  have hb : env "e" * v = y ^ q.den := by simpa [evalWithPowers] using r.base
  refine ⟨⟨d, by simp [DefinedWithPowers, evalWithPowers, he]⟩, ?_⟩
  change evalWithPowers I P (Function.update env "x" y) (.pow (.var "x")
    (.head ⟨"rubi1", "Denominator"⟩ (.args [.var "m"]))) *
    evalWithPowers I P (Function.update env "x" y) (.pow (.var "e") (.int (-1))) = v
  rw [h, zpow_natCast, ← hb]
  simp [evalWithPowers, K.pow_neg_one, he, mul_assoc, mul_comm, mul_left_comm]

/-- Scaled denominator-root substitution with the original phase power intact. -/
def rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot : CalculusRule := { rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot"
  conditions := [.rat (.var "m"), .ne (.var "e") (.int 0)]
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sinh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [.var "m"]))) (.pow (.var "e") (.int (-1)))) (.var "n"))))))) (.var "p"))))] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.x rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.conditions rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.body rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.result
      rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.integrals rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ hc _ _ _ _ r => .mul_right (.root_pow K r)
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.pow (unscale_root_variable K r (env_ne_zero_of_condition_ne_zero
          (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule041XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithScaledRoot.heads]) _ rfl)⟩

/-- Scaled denominator-root substitution with the original phase power intact. -/
def rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot : CalculusRule := { rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot"
  conditions := [.rat (.var "m"), .ne (.var "e") (.int 0)]
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .cosh (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "x") (.head ⟨"rubi1", "Denominator"⟩ (.args [.var "m"]))) (.pow (.var "e") (.int (-1)))) (.var "n"))))))) (.var "p"))))] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.x rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.conditions rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.body rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.result
      rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.integrals rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ hc _ _ _ _ r => .mul_right (.root_pow K r)
      (.pow (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
        (.pow (unscale_root_variable K r (env_ne_zero_of_condition_ne_zero
          (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))))))) (.var rfl) (by decide))

theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule042XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithScaledRoot.heads]) _ rfl)⟩

/-- Denominator-root substitutions with only rationality. -/
def rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot : CalculusRule := { rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot"
  conditions := [.rat (.var "n")] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.x rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.conditions rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.body rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.result
      rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.integrals rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule055XPowerTimesPowerOfLinearInSinhOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

/-- Denominator-root substitutions with only rationality. -/
def rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot : CalculusRule := { rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitution with
  id := "integration.rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot"
  conditions := [.rat (.var "n")] }

/-- The registered denominator meaning used by the substitution. -/
def rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads : List HeadSemantics := [Heads.denominator]

private theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.x rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.conditions rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.body rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.result
      rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.integrals rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun _ _ _ _ _ _ r => .mul_right (.any_power_of_root_substitution K L r) (.pow (.app2 _ (.var rfl) (.app2 _ (.var
    rfl) (.app1 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.root_pow K r)))))) (.var rfl) (by
    decide))

theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

theorem rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads, Heads.denominator], fun E hE => rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi06_01_12Rule056XPowerTimesPowerOfLinearInCoshOfBinomialSubstitutionWithRationalRoot.heads]) _ rfl)⟩

end OSR.Rubi

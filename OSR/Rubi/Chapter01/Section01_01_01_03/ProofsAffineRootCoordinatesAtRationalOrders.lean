module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules007To080AndUnreleasedRules071To073AndVersion4_16Rules007To068
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads

@[expose] public noncomputable section

/-! # Affine root coordinates for every rational source order -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads

def rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder : CalculusRule :=
  { rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution with
    id := "integration.rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:71"
    conditions := [.rat (.var "m"), .ne (.var "b") (.int 0)] }

def rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.x rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.result
      rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.integrals rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"b", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_instance_real :
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_instance_complex :
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03Rule071XPowerTimesTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

def rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder : CalculusRule :=
  { rubi01_01_01_03Rule072ThreeLinearPowersSubstitution with
    id := "integration.rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:72"
    conditions := [.rat (.var "m"), .ne (.var "b") (.int 0)] }

def rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.x rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.conditions rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.body rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.result
      rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.integrals rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inr ⟨"a", "b", by decide, by decide, by decide, fun _ hc
  => env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc =>
  (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_linear_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_linear_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_instance_real :
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03Rule072ThreeLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder_instance_complex :
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03Rule072ThreeLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03Rule072ThreeLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

def rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder : CalculusRule :=
  { rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution with
    id := "integration.rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:73"
    conditions := [.rat (.var "p"), .ne (.var "e") (.int 0)] }

def rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads : List HeadSemantics := [Heads.denominator]

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.x rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.result
      rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.integrals rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.substs :=
  substitutionHoldsForAllExponents_root K A D (.inr (.inl ⟨"e", by decide, by decide, fun _ hc => env_ne_zero_of_condition_ne_zero
  (hc _ (List.mem_of_getElem? (i := 1) rfl)), rfl, rfl⟩)) (by decide) (fun _ hc => (hc _ (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.mul_right (.root_pow K r) (.pow (.linear_of_scaled_root_substitution K r
    (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by decide))) (.pow
    (.linear_of_scaled_root_substitution K r (env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 1) rfl)))) (.var rfl) (by
    decide))

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads, Heads.denominator], fun E hE => rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.heads]) _ rfl)⟩

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_instance_real :
    let env : String → ℝ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.real, PowerExtension.real, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

theorem rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder_instance_complex :
    let env : String → ℂ := fun _ => 1
    (∀ c ∈ rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder.body := by
  norm_num [rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitutionAtAnyRationalOrder, rubi01_01_01_03UnreleasedRule073XPowerTimesTwoLinearPowersSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complex, Function.update, Complex.mem_slitPlane_iff]
  exact ⟨1, by norm_num⟩

end OSR.Rubi

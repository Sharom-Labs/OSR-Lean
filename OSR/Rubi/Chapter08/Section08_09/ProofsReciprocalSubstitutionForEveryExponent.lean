module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
public import OSR.Toolkit.PowerIdentities
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

/-!
# Powers of `x` and of the product logarithm of `a x^n` with `y = 1/x` for every exponent

The rules 8.9 #6, #10, #21, #28, #34 and #43 of Rubi 4.17.3.0 need a negative `n` and, where there is a power `x^m`, an integer `m`. Their variants `DefinedInput` do not: `x^n = y^(-n)` holds wherever `x^n` has a value, over ℝ and over ℂ, so they hold wherever the integrand has a value.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution with
  id := rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #6: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule006PowerOfProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, q2]
    field_simp

/-- The heads `rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule006PowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution with
  id := rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #10: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, s2]
    field_simp

/-- The heads `rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule010XPowerTimesPowerOfProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution with
  id := rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #21: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "d" = d, env "a" = a, env "n" = n at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, q2]
    field_simp

/-- The heads `rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule021OneOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution with
  id := rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #28: every n" }

/-- With `y = 1/x`, `x^n = y^(-n)` wherever `x^n` has a value. -/
theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, q2]
    field_simp

/-- The heads `rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule028PowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution with
  id := rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #34: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "d" = d, env "a" = a, env "n" = n at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, s2]
    field_simp

/-- The heads `rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule034XPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

def rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput : CalculusRule := { rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution with
  id := rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution.id ++ "DefinedInput"
  conditions := []
  description := "Rubi 4.17.3.0 8.9 #43: every m and n" }

/-- With `y = 1/x`, `x^n = y^(-n)` and `x^m = (y^(m + 2))⁻¹ y^2` wherever `x^n` and `x^m` have a value. -/
theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (J : PowerIdentities I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.conditions rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.body rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.result rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.integrals rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.substs := by
  refine L.substitution_reciprocal fun env hc => ⟨1, fun t h => ?_⟩
  simp only [rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput, rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitution] at hc h ⊢
  read_rule at hc h ⊢
  generalize env "m" = m, env "c" = c, env "a" = a, env "n" = n, env "p" = p, env "d" = d at hc h ⊢
  have hn : P.powDefined t n := by simp only [h]
  have t0 := L.pow.ne_zero _ _ hn
  obtain ⟨r1, r2⟩ := J.inv _ _ hn
  rw [show -n = -1 * n by ring] at r1 r2
  have q1 := L.pow.int_defined t⁻¹ 2 (inv_ne_zero t0)
  have q2 := L.pow.pow_int t⁻¹ 2
  push_cast at q1 q2
  have hm : P.powDefined t m := by simp only [h]
  obtain ⟨⟨s1, s2⟩, -⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp_all
  · simp only [r2, s2]
    field_simp

/-- The heads `rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput` uses, with their registered meanings. -/
def rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_real : rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)⟩

theorem rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_complex : rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.HoldsForAllExponentsWithHeads rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput.heads, Heads.productLog], fun E _ => rubi08_09Rule043XPowerTimesPowerOfProductLogOfXPowerOverLinearInProductLogOfXPowerSubstitutionDefinedInput_holds_of_laws (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedQuotientByRoot
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuotientByRootForEveryExponent
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Paired binomial substitutions with a linear product

When `2n = 1`, the roots used to form the new coordinate have exponent one.
For integral source weights and shifted orders, the ordinary algebra of integer
powers applies even where a fractional power of a new base would be undefined.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem linear_pair {E : HeadInterpretation ℂ} {a₁ b₁ a₂ b₂ n v : ℂ} {j k : ℤ}
    (hn : (2 : ℂ) * n = 1) (hab : a₂ * b₁ + a₁ * b₂ = 0)
    (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0)
    (hx : (PowerExtension.complexWithHeads E).powDefined v n)
    (h₁ : (PowerExtension.complexWithHeads E).powDefined (a₁ + b₁ * (PowerExtension.complexWithHeads E).pow v n) (k : ℂ))
    (h₂ : (PowerExtension.complexWithHeads E).powDefined (a₂ + b₂ * (PowerExtension.complexWithHeads E).pow v n) (k : ℂ)) :
    IsQuotientByRootPairAt (PowerExtension.complexWithHeads E) a₁ b₁ a₂ b₂ n j k
      ((k : ℂ) + ((j : ℂ) + 1) * (2 * n)⁻¹) v := by
  let P := PowerExtension.complexWithHeads E
  let L := (InterpretationLaws.complexWithHeads E).pow
  let u₁ := a₁ + b₁ * P.pow v n
  let u₂ := a₂ + b₂ * P.pow v n
  let a := a₁ * a₂
  let w := a + b₁ * b₂ * v
  let y := v * w⁻¹
  have v0 := L.ne_zero _ _ hx
  have u10 := L.ne_zero _ _ h₁
  have u20 := L.ne_zero _ _ h₂
  have a0 := mul_ne_zero ha₁ ha₂
  have hxx : P.pow v n * P.pow v n = v := by
    rw [← ((InterpretationLaws.complexWithHeads E).alg.add _ _ _ hx hx).2,
      show n + n = 1 by linear_combination hn]
    exact Complex.cpow_one _
  have hw : u₁ * u₂ = w := by
    dsimp only [u₁, u₂, w, a]
    linear_combination (P.pow v n) * hab + (b₁ * b₂) * hxx
  have w0 : w ≠ 0 := hw ▸ mul_ne_zero u10 u20
  have y0 : y ≠ 0 := mul_ne_zero v0 (inv_ne_zero w0)
  have z0 : a * w⁻¹ ≠ 0 := mul_ne_zero a0 (inv_ne_zero w0)
  have hs : (k : ℂ) + ((j : ℂ) + 1) = ((k + j + 1 : ℤ) : ℂ) := by push_cast; ring
  have one : ∀ z : ℂ, (PowerExtension.complexWithHeads E).pow z 1 = z := Complex.cpow_one
  have oneP : ∀ z : ℂ, P.pow z 1 = z := Complex.cpow_one
  have zi : ∀ (z : ℂ) (l : ℤ), P.pow z l = z ^ l := Complex.cpow_intCast
  rw [hn, inv_one, mul_one, hs]
  have invN : (2 * n)⁻¹ = 1 := by rw [hn, inv_one]
  have key : IsQuotientByRootAt P a (b₁ * b₂) 1 j k ((k + j + 1 : ℤ) : ℂ) v := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [inv_one, oneP]; simpa using L.int_defined w 1 w0
    · simp only [inv_one, mul_one, oneP]; exact L.int_defined w j w0
    · simp only [inv_one, oneP]; exact by simpa using L.int_defined y 1 y0
    · simp only [inv_one, mul_one, oneP]; refine ⟨L.int_defined y j y0, ?_⟩
      change P.pow y j = P.pow v j * (P.pow w j)⁻¹
      simp [zi, y, mul_zpow, inv_zpow]
    · simp only [oneP]; exact L.int_defined _ _ z0
    · exact L.int_defined a _ a0
    · simp only [oneP]; exact L.int_defined w _ w0
    · simp only [oneP]
      change P.pow (a * w⁻¹) _ * P.pow w _ = P.pow a _
      simp only [zi, ← mul_zpow, inv_mul_cancel_right₀ w0]
  refine ⟨by simpa only [hn] using key, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hn] using L.int_defined v 1 v0
  · simp only [hn, one]; exact L.int_defined w k w0
  · simpa only [invN, Int.cast_one] using L.int_defined u₁ 1 u10
  · simpa only [invN, Int.cast_one] using L.int_defined u₂ 1 u20
  · simp only [invN, hn, inv_one, one]; exact hw
  · simp only [hn, one]
    change P.pow u₁ k * P.pow u₂ k = P.pow w k
    rw [zi, zi, zi, ← mul_zpow, hw]

/-- Integral remaining orders suffice when the paired binomial product has order one. -/
def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct : CalculusRule := { rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected with
  id := "integration.rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct"
  legacyId := rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.legacyId
  offCutComplex := []
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .mul (.int 2) (.var "n")) (.int 1),
    .int (.var "p"), .int (.var "m"), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)] }

def rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct_holds_complex :
    rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.monomial_quotient_by_root_pair_substitution (Q := fun ρ => TermIsDefined _ _ ρ rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected.body)
    (by decide) (fun ρ h => let h' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h; ⟨h', h'⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct] at hc
  read_rule at hc
  obtain ⟨hab, hn, ⟨k,hk⟩, ⟨j,hj⟩, ha₁, ha₂⟩ := hc
  have n0 : env "n" ≠ 0 := by intro h; simp [h] at hn
  refine ⟨n0, fun v hF hx _ => ?_⟩
  simp only [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hF
  read_rule at hF
  rw [hk] at hF
  have hR := linear_pair (j := j) hn hab ha₁ ha₂ hx hF.1.2.2 hF.2.2
  rw [← hk, ← hj] at hR
  refine ⟨hR, ?_⟩
  read_rule
  exact ⟨mul_ne_zero two_ne_zero n0, .inr hR.quotient.coeff⟩

/-- Integral remaining orders suffice when the paired binomial product has order one. -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct : CalculusRule := { rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected with
  id := "integration.rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct"
  legacyId := rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.legacyId
  offCutComplex := []
  conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .eq (.app2 .mul (.int 2) (.var "n")) (.int 1),
    .int (.var "p"), .int (.var "m"), .ne (.var "a1") (.int 0), .ne (.var "a2") (.int 0)] }

def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct_holds_complex :
    rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.monomial_quotient_by_root_pair_substitution (Q := fun ρ => TermIsDefined _ _ ρ rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.body)
    (by decide) (fun ρ h => let h' := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h; ⟨h', h'⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct] at hc
  read_rule at hc
  obtain ⟨hab, hn, ⟨k,hk⟩, ⟨j,hj⟩, ha₁, ha₂⟩ := hc
  have n0 : env "n" ≠ 0 := by intro h; simp [h] at hn
  refine ⟨n0, fun v hF hx _ => ?_⟩
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected] at hF
  read_rule at hF
  rw [hk] at hF
  have hR := linear_pair (j := j) hn hab ha₁ ha₂ hx hF.1.2.2 hF.2.2
  rw [← hk, ← hj] at hR
  refine ⟨hR, ?_⟩
  read_rule
  let P := PowerExtension.complexWithHeads E
  let a₁ := env "a1"
  let a₂ := env "a2"
  let u₁ := a₁ + env "b1" * P.pow v (env "n")
  let u₂ := a₂ + env "b2" * P.pow v (env "n")
  have u10 := L.pow.ne_zero _ _ hF.1.2.2
  have u20 := L.pow.ne_zero _ _ hF.2.2
  have hs : env "p" + (env "m" + 1) * (2 * env "n")⁻¹ = ((k + j + 1 : ℤ) : ℂ) := by
    rw [hk, hj, hn, inv_one, mul_one]; push_cast; ring
  have hs' : env "p" + (env "m" + 1) = ((k + j + 1 : ℤ) : ℂ) := by simpa only [hn, inv_one, mul_one] using hs
  have d₁ := L.pow.int_defined (a₁ * u₁⁻¹) (k + j + 1) (mul_ne_zero ha₁ (inv_ne_zero u10))
  have d₂ := L.pow.int_defined (a₂ * u₂⁻¹) (k + j + 1) (mul_ne_zero ha₂ (inv_ne_zero u20))
  have d₃ := L.pow.int_defined u₁ (k + j + 1) u10
  have d₄ := L.pow.int_defined u₂ (k + j + 1) u20
  refine ⟨?_, ?_⟩
  · simp only [hn, inv_one, mul_one, hs', Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, false_and, false_or, hx, one_ne_zero, not_false_eq_true, and_true, true_and]
    exact ⟨⟨⟨⟨u10, d₁⟩, d₃⟩, u20, d₂⟩, d₄⟩
  · rw [hs]
    simp only [L.pow.pow_int, ← mul_zpow]
    congr 1
    change (a₁ * u₁⁻¹ * u₁ * (a₂ * u₂⁻¹) * u₂) = a₁ * a₂
    have hu₁ : u₁ ≠ 0 := u10
    have hu₂ : u₂ ≠ 0 := u20
    field_simp

/-- The source is defined with integral `p` and a genuinely nonconstant pair. -/
theorem rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a1" ∨ s = "a2" then 2 else if s = "b2" then -1 else if s = "n" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.body := by
  norm_num [rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct, rubi01_01_03_02Rule070XPowerTimesTwoBinomialPowersSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

/-- The source is defined with integral `p` and a genuinely nonconstant pair. -/
theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a1" ∨ s = "a2" then 2 else if s = "b2" then -1 else if s = "n" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct.body := by
  norm_num [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithLinearProduct, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

/-- If both factors are identically one, the substitution is the identity for any source weight. -/
def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors : CalculusRule := { rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected with
  id := "integration.rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors"
  legacyId := rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected.legacyId
  conditions := [.eq (.var "a1") (.int 1), .eq (.var "a2") (.int 1),
    .eq (.var "b1") (.int 0), .eq (.var "b2") (.int 0),
    .eq (.app2 .mul (.int 2) (.var "n")) (.int 1)] }

def rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors_holds_complex :
    rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.heads .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.heads], fun E _ => ?_⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.monomial_quotient_by_root_pair_substitution (Q := fun _ => True) (by decide)
    (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc => ?_
  simp only [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors] at hc
  read_rule at hc
  obtain ⟨ha₁, ha₂, hb₁, hb₂, hn⟩ := hc
  have n0 : env "n" ≠ 0 := by intro h; simp [h] at hn
  refine ⟨n0, fun v _ hx hm => ?_⟩
  have good : ∀ r : ℂ, (PowerExtension.complexWithHeads E).powDefined 1 r := fun _ => .inl Complex.one_mem_slitPlane
  have one : ∀ r : ℂ, (PowerExtension.complexWithHeads E).pow 1 r = 1 := Complex.one_cpow
  have powOne : ∀ x : ℂ, (PowerExtension.complexWithHeads E).pow x 1 = x := Complex.cpow_one
  have h1 : (PowerExtension.complexWithHeads E).powDefined v 1 := by
    simpa using L.pow.int_defined v 1 (L.pow.ne_zero _ _ hx)
  have hR : IsQuotientByRootPairAt (PowerExtension.complexWithHeads E) (env "a1") (env "b1") (env "a2") (env "b2") (env "n") (env "m") (env "p") (env "p" + (env "m" + 1) * (2 * env "n")⁻¹) v := by
    constructor
    · constructor <;> simp only [ha₁, ha₂, hb₁, hb₂, hn, mul_one, zero_mul, add_zero,
        one, inv_one, powOne, good, true_and, h1, hm]
    all_goals simp only [ha₁, ha₂, hb₁, hb₂, hn, mul_one, zero_mul, add_zero, one, inv_one, good, h1]
  refine ⟨hR, ?_⟩
  read_rule
  simp only [ha₁, ha₂, hb₁, hb₂, hn, mul_one, zero_mul, add_zero, one, inv_one, good, hx,
    one_ne_zero, not_false_eq_true, true_and, and_true, or_true]

/-- The identity chart includes noninteger source weights. -/
theorem rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors_instance_complex :
    let E := functionsEqualOne ℂ
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "b1" ∨ s = "b2" then 0 else if s = "n" ∨ s = "m" ∨ s = "p" then 1 / 2 else 1
    (∀ c ∈ rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors.body := by
  norm_num [rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrectedWithUnitFactors, rubi01_01_03_02Rule072XPowerTimesTwoBinomialPowersSubstitutionCorrected, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, PowerExtension.complex,
    Function.update, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

end OSR.Rubi

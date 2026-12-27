module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_04_02.StatedRule004
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_02_04_02.ProofsLocallyConstantFactor
import OSR.SymbolicDerivative.ComplexInverseFunctions
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.PowersOfXOutOfSums
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # The release copy of the trinomial square-root factorization on its slit domain -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- RUBI 4.17.3.0 1.2.4.2 #4: the half-order power exists on the slit of `x`, without parity tests. -/
def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit : CalculusRule := {
  rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting with
  id := "integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit"
  legacyId := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.legacyId
  provenance := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.provenance
  priority := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting.priority
  description := "Rubi 4.17.3.0 1.2.4.2 #4, factor out the half-order power on its slit domain"
}

/-- The release copy uses exactly the same heads as the list variant. -/
noncomputable def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit.heads : List HeadSemantics :=
  rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting.heads

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit_holds_complex :
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit.HoldsForAllExponentsWithHeads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit.heads .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting_holds_off_all_cuts

/-- At x = 1, odd q = 1 with integer m = 1, n = 2 is in this chart. -/
private theorem release_half_order_slit_applies_complex :
    let r := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit
    let env : String → ℂ := fun k => if k = "n" then 2 else if k = "r" then 3 else 1
    let I := FieldInterpretation.complex.withHeadInterpretation HeadInterpretation.none
    let P := PowerExtension.complexWithHeads HeadInterpretation.none
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P env (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  refine ⟨?_, (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨?_, ?_⟩⟩
  all_goals
    simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingHalfOrderSlit, rubi01_02_04_02Version4_16Rule004XPowerOverSqrtOfXPowerSumRewriting,
      List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    read_rule
    norm_num [FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.mem_slitPlane_iff, intValue?_eq_some_iff]

  left
  intro h
  have hs := SymbolicDerivative.FnC.sqrt_sq (3 : ℂ)
  rw [h] at hs
  norm_num at hs

namespace ReleaseHalfOrderMagnitude
open OSR.Toolkit.MagnitudePowerTransfer

abbrev half : Expr := inv (.int 2)
abbrev shift : Expr := add (v "n") (mul (.int (-1)) (v "q"))
abbrev normalized : Expr := add (add (v "a") (mul (v "b") (.pow (v "x") shift)))
  (mul (v "c") (.pow (v "x") (mul (.int 2) shift)))

end ReleaseHalfOrderMagnitude
open ReleaseHalfOrderMagnitude OSR.Toolkit.MagnitudePowerTransfer

/-- RUBI 4.17.3.0 1.2.4.2 #4: extract the magnitude of the real coordinate power and retain its sign. -/
def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude : CalculusRule := {
  rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting with
  id := "integration.rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude"
  conditions := [.eq (v "r") (add (mul (.int 2) (v "n")) (mul (.int (-1)) (v "q")))]
  result := v "I1"
  integrals := [("I1", mul (.pow (phase (v "x")) (v "m"))
    (mul (.pow (magnitude (v "x")) (add (v "m") (mul (.int (-1)) (mul (v "q") half))))
      (.pow (magnitude normalized) (mul (.int (-1)) half))))]
  offCutComplex := []
  description := "Rubi 4.17.3.0 1.2.4.2 #4, factor out the magnitude of the real coordinate power"
}

/-- The real factorization has no registered heads. -/
def rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude.heads : List HeadSemantics := []

theorem rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude_holds_real :
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude.HoldsForAllExponentsWithHeads rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude.heads], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude, rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting, normalized, half, shift, phase, magnitude] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "q" = q, env "r" = r at *
  obtain rfl : 2 * n + -1 * q = r := hc.symm
  obtain ⟨hm, ⟨⟨⟨hq, hn⟩, _⟩, hroot⟩, hInv⟩ := hF
  let N := n + -1 * q
  let W := a + b * x ^ N + c * x ^ (2 * N)
  let D := a * x ^ q + b * x ^ n + c * x ^ (2 * n + -1 * q)
  obtain ⟨hN, eN⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 1 0 N hq hn (by dsimp [N]; push_cast; ring)
  obtain ⟨h2N, e2N⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-2) 2 0 (2 * N) hq hn (by dsimp [N]; push_cast; ring)
  obtain ⟨_, eR⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow (-1) 2 0 (2 * n + -1 * q) hq hn (by push_cast; ring)
  have hq0 : x ^ q ≠ 0 := L.alg.ne_zero x q hq
  simp only [realWithHeads_pow, zpow_neg, zpow_one, zpow_zero, mul_one, zpow_ofNat] at eN e2N eR
  have eD : D = x ^ q * W := by
    dsimp [D, W]
    rw [eN, e2N, eR]
    field_simp
  have hroot0 : √D ≠ 0 := hInv
  have hD : 0 < D := lt_of_le_of_ne hroot.2 (fun h => hroot0 (by rw [← h, Real.sqrt_zero]))
  obtain ⟨hx, hw, eS⟩ := real_pow_mul_eq_abs (p := 2⁻¹) hq (eD ▸ hD)
  have eS' : √D = |x| ^ (q * 2⁻¹) * |W| ^ (2⁻¹ : ℝ) := by
    rw [Real.sqrt_eq_rpow, eD]
    simpa using eS
  let S := MagnitudePowerTransfer.real
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, true_and]
  obtain ⟨hphase, ephase⟩ := S.split hm
  refine ⟨⟨⟨⟨trivial, hx.ne'⟩, hphase⟩, ⟨⟨trivial, .inl hx⟩, ⟨⟨⟨hN, h2N⟩, trivial⟩, .inr (.inl hw)⟩⟩⟩, ?_⟩
  change ((x * |x|⁻¹) ^ m) * (|x| ^ (m + -1 * (q * 2⁻¹)) * |W| ^ (-1 * 2⁻¹ : ℝ)) = x ^ m * (√D)⁻¹
  change (x * |x|⁻¹) ^ m * |x| ^ m = x ^ m at ephase
  rw [eS', mul_inv_rev, Real.rpow_add hx, show -1 * (q * 2⁻¹) = -(q * 2⁻¹) by ring,
    show (-1 * 2⁻¹ : ℝ) = -(2⁻¹) by ring, Real.rpow_neg hx.le, Real.rpow_neg hw.le, ← ephase]
  ring

/-- At x = −1 and q = 1 the original radicand is 3, but `x^(q/2)` has no real value. -/
private theorem release_odd_half_order_magnitude_applies_real :
    let r := rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude
    let env : String → ℝ := fun k => if k = "a" then -2 else if k = "x" then -1 else if k = "c" then 0
      else if k = "n" then 2 else if k = "r" then 3 else 1
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env r.conditions ∧ TermIsDefined I P env r.body := by
  simp only [rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewritingRealMagnitude,
    rubi01_02_04_02Rule004XPowerOverSqrtOfXPowerSumRewriting]
  read_rule
  simp only [realWithHeads_pow, pow_defined_iff_real]
  norm_num [RealPowerIsDefined, Real.rpow_ofNat]
  repeat' apply And.intro
  · exact ⟨1, by norm_num⟩
  · exact ⟨1, by norm_num⟩
  · exact ⟨2, by norm_num⟩
  · exact ⟨3, by norm_num⟩
  · norm_num [intValue?_eq_some_iff]
  · norm_num
  · exact Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 3)

end OSR.Rubi

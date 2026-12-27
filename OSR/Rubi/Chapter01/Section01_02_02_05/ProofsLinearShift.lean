module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_05.StatedRules003To008AndUnreleasedRules008To010
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.QuarticPolynomials
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.2.5: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.conditions rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.body rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.result rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.integrals rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "Q4" [v], dom := fun v => I.ext.fnDefined "Q4" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq_of_exponent_head_eq hX (f := { val := fun v => I.ext.fn "Q4" [v], dom := fun v => I.ext.fnDefined "Q4" [v] }) 4 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_eq_coefficients_of_natDegree_lt_five hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  have d4 := (coefficient_head_eq_polynomial_coeff hC hf 4 (Nat.cast_ofNat (n := 4)).symm).1
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3 d4
  simp only [s1, d0, d1, d2, d3, d4, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3 d4
  generalize I.ext.bind _ [fun v => I.ext.fn "Q4" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Q4" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Q4" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Q4" [v]] [3] = c3 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Q4" [v]] [4] = c4 at hv hr ⊢
  obtain ⟨c40, hq⟩ := hr
  refine ⟨1, fun v => c3 * (4 * c4)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c3 * (4 * c4)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have h1 : c1 = (4 * c2 * c3 * c4 - c3 ^ 3) * (8 * c4 ^ 2)⁻¹ := by field_simp; linear_combination hq
  have e1 : c0 + c3 ^ 4 * (256 * c4 ^ 3)⁻¹ + -1 * c1 * c3 * (8 * c4)⁻¹ + (c2 + -1 * 3 * c3 ^ 2 * (8 * c4)⁻¹) * (c3 * (4 * c4)⁻¹ + t) ^ 2 + c4 * (c3 * (4 * c4)⁻¹ + t) ^ 4 = I.ext.fn "Q4" [t] := by
    rw [hv, h1]; field_simp; ring
  have h2 : P.pow (4 * c4) (-1) = (4 * c4)⁻¹ := by
    have := L.pow.pow_int (4 * c4) (-1)
    rwa [Int.cast_neg, Int.cast_one, zpow_neg_one] at this
  have h3 : P.powDefined (4 * c4) (-1) := by
    have := L.pow.int_defined (4 * c4) (-1) (mul_ne_zero (by norm_num) c40)
    rwa [Int.cast_neg, Int.cast_one] at this
  have e2 : -1 * c3 * (4 * c4)⁻¹ + (c3 * (4 * c4)⁻¹ + t) = t := by ring
  rw [e1, h2, e2]
  exact ⟨mul_ne_zero (by norm_num) c40, hd, one_ne_zero, ⟨⟨.inr h3, hF.1⟩, ⟨⟨mul_ne_zero (by norm_num) (pow_ne_zero 3 c40), mul_ne_zero (by norm_num) c40⟩, mul_ne_zero (by norm_num) c40⟩, hF.2.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_02_02_05UnreleasedRule009PolynomialTimesPolynomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules001To020
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.3.1: linear substitution that removes a term

Rules with `y = α + β x`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (O : InterpretationLawsNearPoint I P) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.conditions rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.body rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.result rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.integrals rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "p" = p at hc ⊢
  obtain ⟨h0, c0, d0⟩ := hc
  refine ⟨1, fun v => v + c * (3 * d)⁻¹, fun v => by read_rule, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  read_rule at hF ⊢
  have e1 : (3 * d * e + -1 * c * f) * (3 * d)⁻¹ + f * (t + c * (3 * d)⁻¹) = e + f * t := by field_simp; ring
  have hb : b = c ^ 2 * (3 * d)⁻¹ := by field_simp; linear_combination -h0
  have e2 : a + -1 * b ^ 2 * (3 * c)⁻¹ + d * (t + c * (3 * d)⁻¹) ^ 3 = a + b * t + c * t ^ 2 + d * t ^ 3 := by
    rw [hb]; field_simp; ring
  rw [e1, e2]
  exact ⟨mul_ne_zero three_ne_zero d0, (hasStrictDerivAt_id t).add_const _, one_ne_zero,
    ⟨⟨mul_ne_zero three_ne_zero d0, hF.1⟩, mul_ne_zero three_ne_zero c0, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution_holds_real : rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.HoldsForAllExponents .real := rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution_holds_of_laws InterpretationLaws.real (.real _) InterpretationLawsNearPoint.real

theorem rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution_holds_complex : rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_03_01Rule017LinearPowerTimesCubicPowerSubstitution_holds_of_laws InterpretationLaws.complex (.complex _) InterpretationLawsNearPoint.complex

theorem rubi01_03_01Rule008PolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_01Rule008PolynomialPowerSubstitution.conditions rubi01_03_01Rule008PolynomialPowerSubstitution.body rubi01_03_01Rule008PolynomialPowerSubstitution.result rubi01_03_01Rule008PolynomialPowerSubstitution.integrals rubi01_03_01Rule008PolynomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_03_01Rule008PolynomialPowerSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq_of_exponent_head_eq hX (f := { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_eq_coefficients_of_natDegree_lt_four hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at hv hr ⊢
  obtain ⟨c30, hq, c20⟩ := hr
  refine ⟨1, fun v => c2 * (3 * c3)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c2 * (3 * c3)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have h1 : c1 = c2 ^ 2 * (3 * c3)⁻¹ := by field_simp; linear_combination -hq
  have e1 : c0 + -1 * c1 ^ 2 * (3 * c2)⁻¹ + c3 * (c2 * (3 * c3)⁻¹ + t) ^ 3 = I.ext.fn "Px" [t] := by
    rw [hv, h1]; field_simp; ring
  rw [e1]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨mul_ne_zero three_ne_zero c20, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rubi01_03_01Rule008PolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule008PolynomialPowerSubstitution.heads rubi01_03_01Rule008PolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule008PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule008PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_01Rule008PolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule008PolynomialPowerSubstitution.heads rubi01_03_01Rule008PolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule008PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule008PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule008PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_01Rule011PolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_01Rule011PolynomialPowerSubstitution.conditions rubi01_03_01Rule011PolynomialPowerSubstitution.body rubi01_03_01Rule011PolynomialPowerSubstitution.result rubi01_03_01Rule011PolynomialPowerSubstitution.integrals rubi01_03_01Rule011PolynomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_03_01Rule011PolynomialPowerSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq_of_exponent_head_eq hX (f := { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_eq_coefficients_of_natDegree_lt_four hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "Px" [v]] [3] = c3 at hv hr ⊢
  have c30 := hr
  refine ⟨1, fun v => c2 * (3 * c3)⁻¹ + v, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => c2 * (3 * c3)⁻¹ + v) 1 t := (hasStrictDerivAt_id t).const_add _
  dsimp only
  have e1 : (2 * c2 ^ 3 + -1 * 9 * c1 * c2 * c3 + 27 * c0 * c3 ^ 2) * (27 * c3 ^ 2)⁻¹ + -1 * (c2 ^ 2 + -1 * 3 * c1 * c3) * (c2 * (3 * c3)⁻¹ + t) * (3 * c3)⁻¹ + c3 * (c2 * (3 * c3)⁻¹ + t) ^ 3 = I.ext.fn "Px" [t] := by
    rw [hv]; field_simp; ring
  rw [e1]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 c30), mul_ne_zero three_ne_zero c30⟩, hF.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rubi01_03_01Rule011PolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule011PolynomialPowerSubstitution.heads rubi01_03_01Rule011PolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule011PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule011PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_01Rule011PolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule011PolynomialPowerSubstitution.heads rubi01_03_01Rule011PolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule011PolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule011PolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule011PolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.conditions rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.body rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.result rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.integrals rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.substs := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution] at hc ⊢
  read_rule at hc ⊢
  generalize env "e" = e, env "f" = f, env "m" = m, env "p" = p at hc ⊢
  obtain ⟨⟨s1, h1⟩, ⟨-, h2⟩, hr⟩ := hc
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "P3" [v], dom := fun v => I.ext.fnDefined "P3" [v] } := (hP _ _).1 h1
  have hdeg := natDegree_eq_of_exponent_head_eq hX (f := { val := fun v => I.ext.fn "P3" [v], dom := fun v => I.ext.fnDefined "P3" [v] }) 3 (by rw [Nat.cast_ofNat]; exact h2)
  have hv := fun t => eval_eq_coefficients_of_natDegree_lt_four hC hf (hdeg.trans_lt (by norm_num)) t
  obtain ⟨d0, d1, d2, d3⟩ := coeff_defined hC hf
  dsimp only [Heads.polynomialCoefficient] at hv d0 d1 d2 d3
  simp only [s1, d0, d1, d2, d3, true_and, and_true] at hr ⊢
  clear h1 h2 hf hdeg d0 d1 d2 d3
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [0] = c0 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [1] = c1 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [2] = c2 at hv hr ⊢
  generalize I.ext.bind _ [fun v => I.ext.fn "P3" [v]] [3] = c3 at hv hr ⊢
  have c30 := hr
  refine ⟨1, fun v => v + c2 * (3 * c3)⁻¹, fun v => rfl, fun t hF => ⟨1, ?_⟩⟩
  have hF := hF.self_of_nhds
  have hd : HasStrictDerivAt (fun v : 𝕜 => v + c2 * (3 * c3)⁻¹) 1 t := (hasStrictDerivAt_id t).add_const _
  dsimp only
  have e1 : (2 * c2 ^ 3 + -1 * 9 * c1 * c2 * c3 + 27 * c0 * c3 ^ 2) * (27 * c3 ^ 2)⁻¹ + -1 * (c2 ^ 2 + -1 * 3 * c1 * c3) * (t + c2 * (3 * c3)⁻¹) * (3 * c3)⁻¹ + c3 * (t + c2 * (3 * c3)⁻¹) ^ 3 = I.ext.fn "P3" [t] := by
    rw [hv]; field_simp; ring
  have e2 : (3 * c3 * e + -1 * c2 * f) * (3 * c3)⁻¹ + f * (t + c2 * (3 * c3)⁻¹) = e + f * t := by field_simp; ring
  rw [e1, e2]
  exact ⟨mul_ne_zero three_ne_zero c30, hd, one_ne_zero, ⟨⟨mul_ne_zero three_ne_zero c30, hF.1⟩, ⟨mul_ne_zero (by norm_num) (pow_ne_zero 2 c30), mul_ne_zero three_ne_zero c30⟩, hF.2.2⟩, by ring, fun z => (one_mul z).symm⟩

theorem rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl)
      (hE Heads.polynomialCoefficient (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_03_01Rule020LinearPowerTimesPolynomialPowerSubstitution.heads]) _ rfl)⟩

end OSR.Rubi

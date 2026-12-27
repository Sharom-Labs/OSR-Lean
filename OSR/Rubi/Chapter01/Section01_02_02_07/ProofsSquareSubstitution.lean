module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_07.StatedRules001To048AndUnreleasedRules025To040AndVersion4_16Rules007To018
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Rubi section 1.2.2.7: substitution of the square

Rules with `y = x^2`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.conditions rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.body rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.result rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.integrals rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 hc.2
  have hall : ∀ u, I.ext.fnDefined "Px" [u] := fun u => (hf.choose_spec u).1
  have h0 := hF.self_of_nhds
  have hsq : P.pow t 2 = t ^ 2 := by simpa using L.pow.pow_int t 2
  have h1 : P.powDefined (d + e * t ^ 2) q := by simp only [h0]
  have h2 : P.powDefined (a + b * t ^ 2 + c * t ^ 4) p := by simp only [h0]
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e4] at h2 ⊢
  have c1 : ContinuousAt (fun u => d + e * u) (t ^ 2) := by fun_prop
  have c2 : ContinuousAt (fun u => a + b * u + c * u ^ 2) (t ^ 2) := by fun_prop
  refine ⟨1 * 2⁻¹, 2 * t, .of_forall fun _ => rfl, by simpa using hasDerivAt_pow 2 t, ?_, ?_⟩
  · filter_upwards [c1.eventually (L.pow.defined_nhds _ _ h1), c2.eventually (L.pow.defined_nhds _ _ h2)] with u h3 h4
    exact ⟨⟨hall u, h3⟩, h4⟩
  · rw [hsq]; ring

theorem rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial], fun E hE => rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial], fun E hE => rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule031XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.conditions rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.body rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.result rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.integrals rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "c" = c, env "p" = p at hc hF ⊢
  have hf : Heads.IsPolynomialFunction { val := fun v => I.ext.fn "Px" [v], dom := fun v => I.ext.fnDefined "Px" [v] } := (hP _ _).1 hc.2
  have hall : ∀ u, I.ext.fnDefined "Px" [u] := fun u => (hf.choose_spec u).1
  have h0 := hF.self_of_nhds
  have hsq : P.pow t 2 = t ^ 2 := by simpa using L.pow.pow_int t 2
  have h1 : P.powDefined (d + e * t ^ 2) q := by simp only [h0]
  have h2 : P.powDefined (a + c * t ^ 4) p := by simp only [h0]
  have e4 : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [e4] at h2 ⊢
  have c1 : ContinuousAt (fun u => d + e * u) (t ^ 2) := by fun_prop
  have c2 : ContinuousAt (fun u => a + c * u ^ 2) (t ^ 2) := by fun_prop
  refine ⟨1 * 2⁻¹, 2 * t, .of_forall fun _ => rfl, by simpa using hasDerivAt_pow 2 t, ?_, ?_⟩
  · filter_upwards [c1.eventually (L.pow.defined_nhds _ _ h1), c2.eventually (L.pow.defined_nhds _ _ h2)] with u h3 h4
    exact ⟨⟨hall u, h3⟩, h4⟩
  · rw [hsq]; ring

theorem rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial], fun E hE => rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads, Heads.isPolynomial], fun E hE => rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_02_02_07Rule032XTimesPolynomialInXSquaredTimesTwoPolynomialPowersSubstitution.heads]) _ rfl)⟩

end OSR.Rubi

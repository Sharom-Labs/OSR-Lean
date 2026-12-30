module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedFactoredQuadratic
import OSR.FractionalPower.PrincipalValues.RulesFromRotatedParameters
import OSR.Toolkit.FactoredSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.ReciprocalOfLinear
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two new factors are nonzero by the original quadratic power and have integral order. -/
def rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts with
    id := "integration.rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder"
    offCutComplex := []
    conditions := .int (.var "p") :: rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.conditions }

def rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_off_all_cuts : rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True)
    (by decide) (fun ρ h => ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder, rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  simp only [one_mul] at hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨j, hj⟩, ⟨M, rfl⟩, e0, hs⟩ := hc
  have hp := hj
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have hw : ∀ᶠ v in 𝓝 t, (c + d * v) ≠ 0 := hF.mono fun v h => L.pow.ne_zero _ _ h.1
  have hQ : ∀ v, (c + d * v) ≠ 0 → (a + b * v ^ 2) * (c + d * v)⁻¹ ^ 2 = b * (d ^ 2)⁻¹ * ((1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) * (1 + -1 * (c + d * s) * (c + d * v)⁻¹)) := fun v h =>
    quadratic_mul_inv_sq_eq_reciprocal_factors e0 h (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : b * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero l0 (inv_ne_zero (pow_ne_zero 2 e0))
  have hD : ∀ v, HasStrictDerivAt (fun v => a + b * v ^ 2) (b * (2 * v)) v := fun v =>
    (((hasStrictDerivAt_pow 2 v).const_mul b).const_add a).congr_deriv (by simp)
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (c + d * v)⁻¹ (2 * p) ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p := by
    filter_upwards [hF, hw] with v h hw
    have h0 := mul_ne_zero (L.pow.ne_zero _ _ h.2) (pow_ne_zero 2 (inv_ne_zero hw))
    rw [hQ v hw] at h0
    have hz := right_ne_zero_of_mul h0
    have hy : 2 * p = ((2 * j : ℤ) : ℂ) := by rw [hp]; push_cast; rfl
    exact ⟨(show _ by rw [hy]; exact L.pow.int_defined _ _ (inv_ne_zero hw)),
      (show _ by rw [hp]; exact L.pow.int_defined _ _ (left_ne_zero_of_mul hz)),
      (show _ by rw [hp]; exact L.pow.int_defined _ _ (right_ne_zero_of_mul hz))⟩
  have hC := reciprocal_power_ratio L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hw, hd] with v h hw ⟨y1, u1, v1⟩
    exact ⟨hQ v hw, hD v, hasStrictDerivAt_inv_linear _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, hasStrictDerivAt_one_sub_mul_inv_linear _ _ _ _ hw, y1, h.2, u1, v1⟩) e0
  refine ⟨-1 * (PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹, fun v => -d * (c + d * v)⁻¹ ^ 2, ?_⟩
  filter_upwards [hF, hC, hw, hd] with v h hC hw ⟨y1, u1, v1⟩
  obtain ⟨r1, r3⟩ := reciprocal_powers_inv L (r := M + 2 * p + 2) (m := M) hw y1 (by ring)
  have r2 := L.alg.ne_zero _ _ r1
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have y2 := L.alg.ne_zero _ _ y1
  have hC' : -1 * (PowerExtension.complexWithHeads E).pow (a + b * v ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * v)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p)⁻¹ = -1 * (PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (PowerExtension.complexWithHeads E).pow (c + d * t)⁻¹ (2 * p) * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * t)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * t)⁻¹) p)⁻¹ := by linear_combination -hC
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hw, hasStrictDerivAt_inv_linear _ _ _ hw, mul_ne_zero (neg_ne_zero.2 e0) (pow_ne_zero 2 (inv_ne_zero hw))⟩, ⟨?_, hC'⟩, ?_, ?_⟩
  · simp only [h, hw, u1, v1, y1, u2, v2, l0, hs1, e0, mul_eq_zero, or_false, not_false_eq_true, and_self, or_true]
  · simp only [u1, v1, r1, r2, l0, hs1, not_false_eq_true, and_self, or_true]
  · rw [← hC', ← r3]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + -1 * d * s) * (c + d * v)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * s) * (c + d * v)⁻¹) p = Y at v2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (c + d * v)⁻¹ (2 * p) = Z at y2 r2 ⊢
    generalize (c + d * v)⁻¹ = y at r2 ⊢
    field_simp

/-- The two new factors are nonzero by the original quadratic power and have integral order. -/
def rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder : CalculusRule :=
  { rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts with
    id := "integration.rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder"
    offCutComplex := []
    conditions := .int (.var "p") :: rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts.conditions }

def rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads : List HeadSemantics := []

private theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_off_all_cuts : rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.HoldsOffAllCutsWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).substitution_holds_with_locally_constant_factor (fun _ => True)
    (by decide) (fun ρ h => ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩)
    (fun ρ => ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1) fun env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have Q := SquareRootLaws.complex E
  simp only [rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder, rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAwayFromBranchCuts] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "c" = c, env "d" = d, env "n" = n, env "a" = a, env "b" = b, env "p" = p at hc hF ⊢
  have pn : (PowerExtension.complexWithHeads E).pow b (-1) = b⁻¹ := by
    simpa using L.pow.pow_int b (-1)
  obtain ⟨⟨j, hj⟩, hN, e0, hs⟩ := hc
  have hp := hj
  have l0 : b ≠ 0 := by
    rintro rfl
    rcases hs.1 with ⟨n, h1, h2⟩ | h
    · rw [FractionalPower.toInt?_neg_one] at h1
      obtain rfl := Option.some.inj h1
      exact h2 (by norm_num) rfl
    · exact L.pow.ne_zero _ _ h rfl
  replace hs := hs.2
  rw [pn] at hs
  have hs1 := hs
  have sq := Q.sq _ hs
  generalize (FieldInterpretation.complex.withHeadInterpretation E).root (-1 * a * b⁻¹) 2 = s at sq hF ⊢
  replace sq : b * s ^ 2 = -a := by rw [sq]; field_simp
  have h1 : b * ((c + -1 * d * s) * (c + d * s)) = b * c ^ 2 + a * d ^ 2 := by field_simp; linear_combination (-d ^ 2) * sq
  have A0 : c + -1 * d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have B0 : c + d * s ≠ 0 := fun h => hN (by rw [← h1, h]; ring)
  have hQ : ∀ v, a + b * v ^ 2 = (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ * ((1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) * (1 + -1 * (c + d * v) * (c + d * s)⁻¹)) := fun v =>
    quadratic_eq_mul_one_sub_div_factors A0 B0 e0 h1 (by field_simp; linear_combination (-d ^ 2) * sq)
  have K0 : (b * c ^ 2 + a * d ^ 2) * (d ^ 2)⁻¹ ≠ 0 := mul_ne_zero hN (inv_ne_zero (pow_ne_zero 2 e0))
  have hd : ∀ᶠ v in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p ∧ (PowerExtension.complexWithHeads E).powDefined (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p := by
    filter_upwards [hF] with v h
    have h0 := L.pow.ne_zero _ _ h.2
    rw [hQ v] at h0
    have hz := right_ne_zero_of_mul h0
    exact ⟨(show _ by rw [hp]; exact L.pow.int_defined _ _ (left_ne_zero_of_mul hz)),
      (show _ by rw [hp]; exact L.pow.int_defined _ _ (right_ne_zero_of_mul hz))⟩
  have hC := eventually_pow_div_mul_pow_eq L (Q := fun v => a + b * v ^ 2) (p := p) K0 (by
    filter_upwards [hF, hd] with v h ⟨u1, v1⟩
    exact ⟨hQ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, hasStrictDerivAt_one_sub_linear_div _ _ _ v, h.2, u1, v1⟩) d
  refine ⟨(PowerExtension.complexWithHeads E).pow (a + b * t ^ 2) p * (d * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * t) * (c + -1 * d * s)⁻¹) p * (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * t) * (c + d * s)⁻¹) p)⁻¹, fun _ => d, ?_⟩
  filter_upwards [hF, hd, hC] with v h ⟨u1, v1⟩ hC
  have u2 := L.alg.ne_zero _ _ u1
  have v2 := L.alg.ne_zero _ _ v1
  have hy : HasStrictDerivAt (fun w => c + d * w) d v := (((hasStrictDerivAt_id v).const_mul d).const_add c).congr_deriv (by simp)
  have m0 := L.alg.ne_zero _ _ h.1
  have c2 : 2 * b ≠ 0 := mul_ne_zero two_ne_zero l0
  refine ⟨⟨hy, e0⟩, ⟨?_, hC⟩, ?_, ?_⟩
  · simp only [h, u1, v1, u2, v2, A0, B0, l0, hs1, e0, mul_eq_zero, or_false, not_false_eq_true, and_self]
  · simp only [h, u1, v1, A0, B0, l0, hs1, not_false_eq_true, and_self]
  · rw [← hC]
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * v) * (c + -1 * d * s)⁻¹) p = X at u2 ⊢
    generalize (PowerExtension.complexWithHeads E).pow (1 + -1 * (c + d * v) * (c + d * s)⁻¹) p = Y at v2 ⊢
    field_simp

theorem rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_complex :
    rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n", "p"]
    [("a", [([], 4)]), ("d", [([], -2)]), ("x", [([], 2)])]
    rubi01_01_02_07Rule057LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

theorem rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_complex :
    rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.HoldsForAllExponentsWithHeads rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder.heads .complex :=
  holdsForAllExponentsWithHeads_of_rotated ["n", "p"]
    [("a", [([], 4)]), ("d", [([], -2)]), ("x", [([], 2)])]
    rubi01_01_02_07Rule066LinearPowerTimesQuadraticBinomialPowerSubstitutionAtIntegralBinomialOrder_holds_off_all_cuts (by decide) (.inl (by decide)) (.inl rfl)

end OSR.Rubi

module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules093To104WithPowersOfLinearInArccotOrArctan
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section
noncomputable section

/-! # Rubi section 5.3.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 5.3.4 #102: splitting into two integrals. -/
theorem rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (atc : ArctanDerivativeLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.conditions
      rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.body rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.result
      rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion.integrals := by
  intro env hcs t hF
  simp [rubi05_03_04Rule102XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotExpansion, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env
    "p" = p, env "q" = q at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, ⟨hbc, hbd⟩, hbe⟩ := hF
  obtain ⟨he1, hi1, hi2, hl1, hi3, hl2, hn1⟩ := hcs
  subst he1
  have hl1 := ord.2 _ hl1
  have hl2 := ord.1 _ hl2
  have hbdi : ∀ᶠ x in 𝓝 t, ¬1 + (c * x)⁻¹ ^ 2 = 0 ∨ P.powDefined (1 + (c * x)⁻¹ ^ 2) (-1) :=
    hbd.mono fun x h => Or.inl (atc.ne _ h)
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  obtain ⟨hbca0, hbcb0⟩ :=
    hbc.self_of_nhds.elim id fun h => by simpa [not_or] using K.ne_zero _ _ h
  have hbe0 := K.ne_zero _ _ hbe.self_of_nhds
  have hbdi0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbdi.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined x (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (d + c ^ 2 * d * x ^ 2) (q + 1) :=
    hbb.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine ((h1.const_mul _).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = P.pow (d + c ^ 2 * d * t ^ 2) q *
    (d + c ^ 2 * d * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbb0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow t (m + (-2)) = P.pow t m / t ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hbd hbe hbdi hd1 hd2 h1 h2 hp1 hp2
  generalize P.pow (a + b * I.arctan ((c * t)⁻¹)) p = W1 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) (q + 1) = W2 at *
  generalize P.pow (d + c ^ 2 * d * t ^ 2) q = W3 at *
  generalize I.arctan ((c * t)⁻¹) = z1 at *
  generalize P.pow t (m + (-2)) = W4 at *
  generalize P.pow t m = W5 at *
  have hfa1 : 1 + (c * t)⁻¹ ^ 2 = (1 + c ^ 2 * t ^ 2) * ((c * t) ^ 2)⁻¹ := by field_simp <;> ring
  have hfa2 : d + c ^ 2 * d * t ^ 2 = d * (1 + c ^ 2 * t ^ 2) := by ring
  simp only [hfa1, hfa2] at *
  have hzW0 : 1 + c ^ 2 * t ^ 2 ≠ 0 := left_ne_zero_of_mul hbdi0
  generalize hzW : 1 + c ^ 2 * t ^ 2 = zW at *
  have hfd_d : d ≠ 0 := by grind
  generalize hz7 : a + b * z1 = z7 at *
  field_simp
  subst hz7
  grind

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.conditions rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.body rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.result rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "m" = m, env "d" = d, env "e" = e, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "p" = p at *
  obtain ⟨rfl, ⟨k1, rfl⟩, ⟨k2, hi1⟩, -, ⟨k3, rfl⟩, -, H1, H2, H3, H4, H5, H6⟩ := hc
  obtain rfl : q = (k2 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨⟨H7, H8⟩, H9, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜)) (r := x ^ k3) k3 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hn1 : a + I.arctan (c * x)
      * b ≠ 0 := fun h => (L.pow.ne_zero _ _ H10) (by linear_combination h)
  have hp2 := L.pow_eq_of_zpow_eq (v := a + b * I.arctan (c * x)) (e := (k1 : 𝕜)) (r := (a + I.arctan (c
      * x) * b) ^ k1) k1 (L.pow.ne_zero _ _ H10)
      (by ring) (by
      rw [show a + b * I.arctan (c * x) = (a + I.arctan (c * x) * b) by ring, ])
  have hz1 : x ^ (k3 - 2) = x ^ k3
      * (x ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k3) (L.pow.ne_zero _ _ H7) 1 (-2) (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_zpow_eq (v := x) (e := (k3 : 𝕜) + -1 * 2) (r := x ^ k3
      * (x ^ 2)⁻¹) (k3 - 2) ((L.pow.ne_zero _ _ H7))
      (by push_cast; ring) (hz1)
  have hp4 := L.shift (v := d + c ^ 2 * d * x ^ 2) (e := (k2 : 𝕜) / 2 + 1) (r := P.pow (d + c ^ 2
      * d * x ^ 2) ((k2 : 𝕜) / 2) * (d + c ^ 2 * d * x ^ 2)) 1 1 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  refine ⟨⟨⟨⟨hp3.1, hp4.1⟩, H9, hp2.1⟩, ⟨hp3.1, H8⟩, H9, hp2.1⟩, ⟨H3, H3⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H7)
  generalize I.arctan (c * x) = X1 at *
  generalize P.pow (d + c ^ 2 * d * x ^ 2) ((k2 : 𝕜) / 2) = X2 at *
  generalize x ^ k3 = X3 at *
  generalize (a + X1 * b) ^ k1 = X4 at *
  field_simp
  ring

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_real : rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.HoldsForAllExponents .real := rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws InterpretationLaws.real

theorem rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_complex : rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi05_03_04Rule101XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanExpansion_holds_of_laws InterpretationLaws.complex

end

end OSR.Rubi

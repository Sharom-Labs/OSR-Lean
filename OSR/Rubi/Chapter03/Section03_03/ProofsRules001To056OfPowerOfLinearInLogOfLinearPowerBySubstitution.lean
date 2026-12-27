module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter03.Section03_03.ProofsRule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitution
public import OSR.Rubi.Chapter03.Section03_03.ProofsRule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitution
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules001To002OfPowerOfLinearInLogOfLinearPowerBySubstitution
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules024To025OfXPowerAndBinomialPowerAndPowerOfLinearInLogOfLinearPower -- shake: keep (proof discovery)
public import OSR.Rubi.Chapter03.Section03_03.ProofsRules052To057
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PowerWeight
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 3.3: proofs for every exponent -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.conditions rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.body rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.result rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.integrals := by
  refine L.reduction_holds (derivative% rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg,
      zpow_ofNat, pow_one, IsDifferentiableTerm] at hc hF ⊢
  generalize env "m" = m, env "f" = f, env "g" = g, env "q" = q, env "a" = a, env "b" = b,
      env "c" = c, env "d" = d, env "e" = e, env "n" = n, env "p" = p at *
  obtain ⟨rfl, k1, hi1⟩ := hc
  obtain rfl : m = (k1 : 𝕜) := by linear_combination hi1
  obtain ⟨⟨H1, H2, H3⟩, ⟨H4, H5⟩, H6⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := x) (e := (k1 : 𝕜)) (r := x ^ k1) k1 (L.pow.ne_zero _ _ H1)
      (by ring) (rfl)
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H1)
  have hn1 : f * x + g ≠ 0 := fun h => (L.pow.ne_zero _ _ H3) (by
    rw [show f + g * x⁻¹ = (f * x + g) * (1 / x) by field_simp, h, zero_mul])
  have hz1 : x ^ (-k1) = (x ^ k1)⁻¹ := zpow_eq_of_exponent_shift (n := k1) (L.pow.ne_zero _ _ H1) (-1) 0 (by ring)
      (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.pow_eq_of_zpow_eq (v := f + g * x⁻¹) (e := (k1 : 𝕜)) (r := (f * x + g) ^ k1 * (x ^ k1)⁻¹) k1
      (L.pow.ne_zero _ _ H3)
      (by ring) (by
      rw [show f + g * x⁻¹ = (f * x + g) * x ^ (-1 : ℤ) by
          field_simp, mul_zpow, ← zpow_mul x, show (-1 : ℤ) * k1 = -k1 by ring, hz1])
  have hn2 : g + f * x ≠ 0 := fun h => hn1 (by linear_combination h)
  have hp3 := L.pow_eq_of_zpow_eq (v := g + f * x) (e := (k1 : 𝕜)) (r := (f * x + g) ^ k1) k1 (hn2)
      (by ring) (by
      rw [show g + f * x = (f * x + g) by ring, ])
  simp only [hp1.2, hp2.2, hp3.2]
  refine ⟨⟨hp3.1, ⟨H4, H5⟩, H6⟩, ?_⟩
  have hx2 : x ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow.ne_zero _ _ H1))
  generalize P.pow (d + e * x) n = X1 at *
  generalize x ^ k1 = X2 at *
  generalize (f * x + g) ^ k1 = X3 at *
  generalize I.ln (c * X1) = X4 at *
  generalize P.pow (a + b * X4) p = X5 at *
  field_simp

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_real : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .real := rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws InterpretationLaws.real

theorem rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_complex : rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi03_03Rule024XPowerTimesBinomialPowerTimesPowerOfLinearInLogOfLinearPowerRewriting_holds_of_laws InterpretationLaws.complex

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.x rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
        rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
        rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex : rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_03Rule001PowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.x rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
        rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
        rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  have h1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0 h1
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "f") * ((env "d") + (env "e") * v) * ((env "d"))⁻¹ = (env "f") + (env "g") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h1]; linear_combination v * hq
  rw [e1]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex : rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_03Rule002LinearPowerTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.x rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
        rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
        rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 6) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "g") * ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "f") + (env "g") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h0]; linear_combination -hq
  have e2 : ((env "e") * (env "h") + -((env "d") * (env "i"))) * ((env "e"))⁻¹ + (env "i") *
      ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "h") + (env "i") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex : rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_03Rule023TwoLinearPowersTimesPowerOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.x rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
        rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
        rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have hq := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have h1 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at hq h0 h1
  refine ⟨fun _ => ((env "e"))⁻¹, fun v => (env "d") + (env "e") * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : (env "k") * ((env "d") + (env "e") * v) * ((env "d"))⁻¹ = (env "k") + (env "l") * v :=
      by
    rw [mul_inv_eq_iff_eq_mul₀ h1]; linear_combination v * hq
  have e2 : ((env "e") * (env "i") + -((env "d") * (env "j"))) * ((env "e"))⁻¹ + (env "j") *
      ((env "d") + (env "e") * v) * ((env "e"))⁻¹ = (env "i") + (env "j") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "e" (by decide) (by decide)]; exact h0,
    hE "e" (by decide) (by decide)⟩, by
        tauto, (env "e"), by simpa using (hasStrictDerivAt_id v).const_mul (env "e"), h0, ?_⟩
  field_simp

theorem rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex : rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_03Rule047LinearPowerTimesPowerOfLinearInLogOfLinearPowerTimesLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst {𝕂 : Type} [RCLike 𝕂] {I : FieldInterpretation 𝕂} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    SubstitutionHoldsForAllExponents I P rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.x rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.conditions
        rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.body rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.result rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.integrals
        rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_of_factor_derivative_zero (x := "x") (N := "I1") (by decide) fun env hc => ?_
  have h0 := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (List.mem_of_getElem? (i := 1) rfl))
  simp [TermIsDefined, exprValue, ConditionHolds] at h0
  refine ⟨fun _ => ((env "l"))⁻¹, fun v => (env "k") + (env "l") * v, fun v hF => ?_⟩
  simp only [rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, Expr.closed] at hF ⊢
  have e1 : ((env "d") * (env "l") + -((env "e") * (env "k"))) * ((env "l"))⁻¹ + (env "e") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "d") + (env "e") * v := by
    field_simp; ring
  have e2 : ((env "i") * (env "l") + -((env "j") * (env "k"))) * ((env "l"))⁻¹ + (env "j") *
      ((env "k") + (env "l") * v) * ((env "l"))⁻¹ = (env "i") + (env "j") * v := by
    field_simp; ring
  rw [e1, e2]
  refine ⟨hasDerivAt_const _ _, fun E hE _ => ⟨by rw [hE "l" (by decide) (by decide)]; exact h0,
    hE "l" (by decide) (by decide)⟩, by
        tauto, (env "l"), by simpa using (hasStrictDerivAt_id v).const_mul (env "l"), h0, ?_⟩
  field_simp

theorem rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_complex : rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
    rubi03_03Rule056LinearPowerTimesTwoFactorsOfLinearInLogOfLinearPowerSubstitutionNondegenerate_holds_of_laws_subst InterpretationLaws.complex

end OSR.Rubi

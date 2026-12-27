module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
public import OSR.Toolkit.LinearCombinationNear
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.QuotientRoot
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

/-! Roots of a quotient of linear terms -/

section

open OSR OSR.Calculus OSR.FractionalPower

/-- The root of a quotient, with `x ^ n` for an integer `1 / n`. -/
theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.x rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.conditions rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.body rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.result
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.integrals rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 8) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 5) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  replace hz : (env "n")⁻¹ = z := by
    simpa only [evalWithPowers_mul, evalWithPowers_inv K, evalWithPowers_int, evalWithPowers_var, Int.cast_one, one_mul] using hz
  refine ⟨q, (env "n")⁻¹, hq, he, hE, fun E hE' => ?_, fun v hF => ?_⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    have hn' := hE' "n" (by decide) (by decide)
    refine ⟨⟨d, definedWithPowers_inv _ trivial (by rwa [evalWithPowers_var, hn'])⟩, ?_⟩
    rw [evalWithPowers_mul, h, evalWithPowers_inv K, evalWithPowers_var, hn', hE' "e" (by decide) (by decide),
      hE' "a" (by decide) (by decide), hE' "b" (by decide) (by decide),
      hE' "c" (by decide) (by decide), hE' "d" (by decide) (by decide)]
  have hv : P.powDefined v (env "n") := by
    simpa [Expr.closed, evalWithPowers] using hF.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq_add_int (-1) hv (by push_cast; ring)
  refine ⟨hF, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalWithPowers],
    A.ne_zero _ _ hv, by simpa [evalWithPowers] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := evalWithPowers_mul_inv_parameter_int (I := I) (P := P) K (A := B) (r := .int 1) (j := 1) hn' hz' trivial rfl
  obtain ⟨hs, ht⟩ := evalWithPowers_sub_one_and_add_one d₁ e₁
  refine ⟨_, _, _, 1, hs, ht, (h _ _ _ hs ht).2.2, (mul_one _).symm, ?_⟩
  rw [mul_one, root_zpow_mul_derivative_eq_zpow_sub_one K A hn hz hv, sub_self, zpow_zero, mul_one]
  rfl

theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.denominator], fun E hE => rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads, Heads.denominator], fun E hE => rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate.heads]) _ rfl)⟩

/-- The root of a quotient, times `x ^ m`. -/
theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.x rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.conditions rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.result
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.integrals rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .var "x") K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 8) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := exists_int_eq_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  refine ⟨q, 1, hq, he, hE, fun E hE' => ?_, fun v hF => ⟨hF.2, v, 1, by simp [evalWithPowers], ?_,
    (hasStrictDerivAt_id v).congr_of_eventuallyEq (.of_forall fun w => by simp [evalWithPowers]), one_ne_zero, fun B hB M hM h => ?_⟩⟩
  · obtain ⟨d, h⟩ := quotientFactor_eval (P := P) (A := E) D ((hE' "p" (by decide) (by decide)).trans hq)
    refine ⟨d, h.trans ?_⟩
    rw [mul_one, hE' "e" (by decide) (by decide), hE' "a" (by decide) (by decide),
      hE' "b" (by decide) (by decide), hE' "c" (by decide) (by decide),
      hE' "d" (by decide) (by decide)]
  · have := K.ne_zero _ _ (hF.1.2.2.resolve_left (by simp [Expr.closed]))
    simpa [evalWithPowers] using this
  · have hs : DefinedWithPowers I P B (.var "m") ∧ evalWithPowers I P B (.var "m") = m :=
      ⟨trivial, (hB "m" (by decide)).trans hm⟩
    have ht : DefinedWithPowers I P B (.app2 .add (.var "m") (.int 2)) ∧
        evalWithPowers I P B (.app2 .add (.var "m") (.int 2)) = (m + 2 : ℤ) :=
      ⟨⟨trivial, trivial⟩, by rw [evalWithPowers_add, hs.2, evalWithPowers_int]; push_cast; rfl⟩
    refine ⟨m, _, _, 1, hs, ht, (h m _ _ hs ht).2.2, (mul_one _).symm, ?_⟩
    rw [show rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.body = .app2 .mul (.pow (.var "x") (.var "m"))
      (.pow (quotientBase (.var "x")) (.var "p")) from rfl, evalWithPowers_mul, mul_comm, mul_one, mul_one, mul_one]
    congr 1
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]

theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads, Heads.denominator], fun E hE => rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads]) _ rfl)⟩

theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads, Heads.denominator], fun E hE => rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate.heads]) _ rfl)⟩

end

end OSR.Rubi

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLawsNearPoint I P)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning)
    (hQ : I.ext.GivesMeaning Heads.polynomialQuotient.sym Heads.polynomialQuotientMeaning)
    (hR : I.ext.GivesMeaning Heads.polynomialRemainder.sym Heads.polynomialRemainderMeaning)
    (hI : I.ext.GivesMeaning Heads.identicallyEqual.sym Heads.identicallyEqualMeaning) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.conditions rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.body rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.result rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, conditionHoldsWithPowers_pred,
    evalBodies, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers, eval, evalArguments, Defined, DefinedArguments, DefinedSomewhere, DefinedSomewhereWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.cast_zero] at hc hF ⊢
  generalize env "p" = p, env "q" = q at *
  obtain ⟨⟨s1, h1⟩, ⟨s2, h0⟩, ⟨-, h2⟩, ⟨k, rfl⟩, -⟩ := hc
  obtain ⟨⟨hu, -, hp⟩, hQx, hq⟩ := hF
  have h3 := L.pow.ne_zero _ _ hq
  have h4 := L.pow.ne_zero _ _ hp
  have r := poly_quotient_mul hP hQ hR hI
    (g := ⟨fun v => I.ext.fn "Qx" [v], fun v => I.ext.fnDefined "Qx" [v]⟩) h1 h2
    (fun _ => rfl) (fun _ => rfl) ((hP _ _).1 h0) ⟨x, h3⟩ x
  dsimp only [Heads.polynomialQuotient] at r
  have h5 := left_ne_zero_of_mul (r.2 ▸ h4)
  have p1 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h4 rfl rfl
  have p2 := L.pow_eq_of_zpow_eq (e := (k : 𝕜)) k h5 rfl rfl
  have p3 := L.shift (e := (k : 𝕜) + q) 1 k hq rfl (by push_cast; ring) rfl
  refine ⟨⟨⟨hu, ⟨⟨s1, s2⟩, r.1⟩, p2.1⟩, hQx, p3.1⟩, ?_⟩
  rw [p1.2, p2.2, p3.2, zpow_one, ← r.2, mul_zpow]
  ring

theorem rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.realWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl)⟩

theorem rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads, Heads.isPolynomial, Heads.polynomialQuotient,
      Heads.polynomialRemainder, Heads.identicallyEqual],
      fun E hE => rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting_holds_of_laws (InterpretationLawsNearPoint.complexWithHeads E) (hE Heads.isPolynomial (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialQuotient (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.polynomialRemainder (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl) (hE Heads.identicallyEqual (by simp [rubi01_04_01Rule023FunctionTimesTwoPolynomialPowersRewriting.heads]) _ rfl)⟩

end

end OSR.Rubi

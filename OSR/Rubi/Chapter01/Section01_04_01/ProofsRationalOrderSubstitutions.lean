module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules006To080
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules022To061
public import OSR.Toolkit.RootSubstitution
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.QuotientRoot
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Rubi §1.4.1: rational-order substitutions without selection guards -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The same substitution, retaining only the conditions used to justify the change of variable. -/
def rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders : CalculusRule := { rubi01_04_01Rule041XPowerTimesFunctionSubstitution with
  id := "integration.rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders"
  conditions := [.rat (.var "m")] }

/-- The semantic heads in the substitution formula. -/
noncomputable def rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.x rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.conditions rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.body rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.result
      rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.integrals rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .mul_right (.root_pow K r) (.fn _ (.cons (.variable_of_root_substitution K r) .nil))

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads, Heads.denominator], fun E hE => rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads]) _ rfl)⟩

theorem rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads, Heads.denominator], fun E hE => rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders.heads]) _ rfl)⟩

/-- The same substitution, retaining only the conditions used to justify the change of variable. -/
def rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards : CalculusRule := { rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate with
  id := "integration.rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards"
  conditions := [.rat (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

/-- The semantic heads in the substitution formula. -/
noncomputable def rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.x rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.conditions rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.body rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.result
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.integrals rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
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

theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

theorem rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

/-- The same substitution, retaining only the conditions used to justify the change of variable. -/
def rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards : CalculusRule := { rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate with
  id := "integration.rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards"
  conditions := [.rat (.var "p"),
    .int (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

/-- The semantic heads in the substitution formula. -/
noncomputable def rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.x rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.conditions rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.body rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.result
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.integrals rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .var "x") K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 3) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := exists_int_eq_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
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
    rw [show rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.body = .app2 .mul (.pow (.var "x") (.var "m"))
      (.pow (quotientBase (.var "x")) (.var "p")) from rfl, evalWithPowers_mul, mul_comm, mul_one, mul_one, mul_one]
    congr 1
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]

theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

theorem rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

/-- The same substitution, retaining only the conditions used to justify the change of variable. -/
def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards : CalculusRule := { rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate with
  id := "integration.rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards"
  conditions := [.rat (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

/-- The semantic heads in the substitution formula. -/
noncomputable def rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.x rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.conditions rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.body rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.result
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.integrals rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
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
    simpa [Expr.closed, evalWithPowers] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq_add_int (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalWithPowers],
    A.ne_zero _ _ hv, by simpa [evalWithPowers] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := evalWithPowers_mul_inv_parameter_int (I := I) (P := P) K (A := B) (r := .int 1) (j := 1) hn' hz' trivial rfl
  obtain ⟨hs, ht⟩ := evalWithPowers_sub_one_and_add_one d₁ e₁
  have hU := evalWithPowers_root_quotient_eq_variable K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNumerator quotientDenominator
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : EqualValues I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [evalWithPowers_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  rw [show rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.body = .app2 .mul
    (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_zpow_mul_derivative_eq_zpow_sub_one K A hn hz hv, sub_self, zpow_zero, one_mul, evalWithPowers_mul, e, mul_comm]

theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

theorem rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

/-- The same substitution, retaining only the conditions used to justify the change of variable. -/
def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards : CalculusRule := { rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate with
  id := "integration.rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards"
  conditions := [.rat (.var "p"),
    .int (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))),
    .int (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "d"))) (.int 0)] }

/-- The semantic heads in the substitution formula. -/
noncomputable def rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads : List HeadSemantics := [OSR.Heads.denominator]

theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.x rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.conditions rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.body rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.result
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.integrals rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.substs := by
  refine substitutionHoldsForAllExponents_quotient (X := .pow (.var "x") (.var "n")) K A D fun env hc => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 0) rfl)).2
  have he : env "e" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 3) rfl))
  have hE : env "b" * env "c" - env "a" * env "d" ≠ 0 := by
    have h := (hc _ (List.mem_of_getElem? (i := 5) rfl)).2.2
    simp only [evalWithPowers_mul, evalWithPowers_add, evalWithPowers_int, evalWithPowers_var] at h
    exact fun h0 => h (by push_cast; linear_combination h0)
  obtain ⟨m, hm⟩ := exists_int_eq_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
  have hn : env "n" ≠ 0 := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 4) rfl))
  obtain ⟨z, hz⟩ := exists_int_eq_of_int_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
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
    simpa [Expr.closed, evalWithPowers] using hF.2.1.1.2.2.2.2.2
  have hv₀ := K.ne_zero _ _ hv
  have hv₁ : P.powDefined v (env "n" - 1) := K.defined_of_eq_add_int (-1) hv (by push_cast; ring)
  refine ⟨hF.2, P.pow v (env "n"), env "n" * P.pow v (env "n" - 1), by simp [evalWithPowers],
    A.ne_zero _ _ hv, by simpa [evalWithPowers] using K.hasStrictDerivAt hv,
    mul_ne_zero hn (A.ne_zero _ _ hv₁), fun B hB M hM h => ?_⟩
  have hn' : B "n" ≠ 0 := by rwa [hB "n" (by decide)]
  have hz' : (B "n")⁻¹ = z := by rwa [hB "n" (by decide)]
  obtain ⟨d₁, e₁⟩ := evalWithPowers_mul_inv_parameter_int (I := I) (P := P) K (A := B) (r := .app2 .add (.var "m") (.int 1)) (j := m + 1) hn' hz' ⟨trivial, trivial⟩ (by
    rw [evalWithPowers_add, evalWithPowers_var, hB "m" (by decide), hm, evalWithPowers_int]
    push_cast
    rfl)
  obtain ⟨hs, ht⟩ := evalWithPowers_sub_one_and_add_one d₁ e₁
  have hU := evalWithPowers_root_quotient_eq_variable K A hn' hz' (by rwa [hB "n" (by decide)]) hM quotientNumerator quotientDenominator
    ⟨(h _ _ _ hs ht).1.1.1, (h _ _ _ hs ht).1.2.trans (by rw [hB "n" (by decide)])⟩
    ⟨(h _ _ _ hs ht).2.1.1.1, (h _ _ _ hs ht).2.1.2⟩
  have hu : EqualValues I P (Function.update env "x" v) B (.pow (.fn "u" (.args [.var "x"])) (.var "r"))
      (.pow (.fn "u" (.args [_])) (.var "r")) :=
    .pow (.fn _ (.cons (fun _ => ⟨hU.1, hU.2.trans (by rw [evalWithPowers_var, Function.update_self])⟩) .nil))
      (.var ((hB "r" (by decide)).trans (Function.update_of_ne (by decide) _ _).symm)) (by decide)
  obtain ⟨d, e⟩ := hu hF.1.2
  refine ⟨_, _, _, _, hs, ht, ⟨(h _ _ _ hs ht).2.2, d⟩, rfl, ?_⟩
  have hx : evalWithPowers I P (Function.update env "x" v) (.pow (.var "x") (.var "m")) = v ^ m := by
    simp only [evalWithPowers, Function.update_self, Function.update_of_ne (show "m" ≠ "x" by decide), hm, K.pow_int]
  rw [show rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.body = .app2 .mul
    (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.fn "u" (.args [.var "x"])) (.var "r")))
    (.pow (quotientBase (.pow (.var "x") (.var "n"))) (.var "p")) from rfl, root_zpow_mul_derivative_eq_zpow_sub_one K A hn hz hv, add_sub_cancel_right, evalWithPowers_mul, evalWithPowers_mul, e, hx]
  ring

theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.realWithHeads E) (Toolkit.PowerAlgebraLaws.real_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩

theorem rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads, Heads.denominator], fun E hE => rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards_holds_of_laws
    (PowerDerivativeLaws.complexWithHeads E) (Toolkit.PowerAlgebraLaws.complex_with_heads E)
    (hE Heads.denominator (by simp [rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards.heads]) _ rfl)⟩


/-- A common applicable point in the widened charts, including integer orders and `b = 0`. -/
example :
    let E : HeadInterpretation ℝ := { (HeadInterpretation.none : _) with
      fn := fun _ _ => 2, fnDefined := fun _ _ => True }
    let env : String → ℝ := fun s => if s = "a" ∨ s = "p" ∨ s = "m" then 2
      else if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "n" ∨ s = "x" then 1 else 0
    ∀ rule ∈ [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards],
      AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        env rule.conditions ∧
      TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
        env rule.body := by
  have hq : ∃ q : ℚ, (2 : ℝ) = (q : ℝ) := ⟨2, by norm_num⟩
  have h₁ : ∃ k : ℤ, (1 : ℝ) = (k : ℝ) := ⟨1, by norm_num⟩
  have h₂ : ∃ k : ℤ, (2 : ℝ) = (k : ℝ) := ⟨2, by norm_num⟩
  dsimp only

  intro rule hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders,
      rubi01_04_01Rule041XPowerTimesFunctionSubstitution,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      quotientBase, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.real, PowerExtension.realWithHeads,
      hq, h₁, h₂, Real.one_rpow]

/-- A common applicable point in the widened charts, including integer orders and `b = 0`. -/
example :
    let E : HeadInterpretation ℂ := { (HeadInterpretation.none : _) with
      fn := fun _ _ => 2, fnDefined := fun _ _ => True }
    let env : String → ℂ := fun s => if s = "a" ∨ s = "p" ∨ s = "m" then 2
      else if s = "c" ∨ s = "d" ∨ s = "e" ∨ s = "n" ∨ s = "x" then 1 else 0
    ∀ rule ∈ [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards],
      AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        env rule.conditions ∧
      TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        env rule.body := by
  have hq : ∃ q : ℚ, (2 : ℂ) = (q : ℂ) := ⟨2, by norm_num⟩
  have h₁ : ∃ k : ℤ, (1 : ℂ) = (k : ℂ) := ⟨1, by norm_num⟩
  have h₂ : ∃ k : ℤ, (2 : ℂ) = (k : ℂ) := ⟨2, by norm_num⟩
  dsimp only

  intro rule hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [rubi01_04_01Rule041XPowerTimesFunctionSubstitutionForRationalOrders,
      rubi01_04_01Rule041XPowerTimesFunctionSubstitution,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule060PowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule061XPowerTimesPowerOfQuotientOfLinearByLinearSubstitutionNondegenerate,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule064PolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionWithSubstitutionGuards,
      rubi01_04_01Rule065XPowerTimesPolynomialPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitutionNondegenerate,
      quotientBase, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complex, PowerExtension.complexWithHeads,
      hq, h₁, h₂, Complex.mem_slitPlane_iff, Complex.one_cpow]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules085To086
import Mathlib.Data.String.Basic
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private abbrev affineRootIndex : Expr := .fn "k" (.args [.var "n"])
private abbrev affineRootSource (o : UnaryOperation) : Expr :=
  (.app2 .mul (.pow (.app2 .add (.var "g") (.app2 .mul (.var "h") (.var "x"))) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 o (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "n"))))))) (.var "p")))
private abbrev affineRootTarget (o : UnaryOperation) : Expr :=
  (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 o (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .mul (.fn "k" (.args [(.var "n")])) (.var "n")))))))) (.var "p")) (.app2 .mul (.pow (.var "x") (.app2 .add (.fn "k" (.args [(.var "n")])) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.app2 .add (.app2 .mul (.var "f") (.var "g")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.var "h"))) (.app2 .mul (.var "h") (.pow (.var "x") (.fn "k" (.args [(.var "n")]))))) (.var "m"))))
private abbrev affineRootResult : Expr :=
  (.app2 .mul (.app2 .mul (.fn "k" (.args [(.var "n")])) (.pow (.pow (.var "f") (.app2 .add (.var "m") (.int 1))) (.int (-1)))) (.var "I1"))
private abbrev affineRootChange : Expr :=
  (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.app2 .mul (.int 1) (.pow (.fn "k" (.args [(.var "n")])) (.int (-1)))))

private theorem affine_root_sine_or_cosine_holds {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : PowerAlgebraLaws I P) (R : PowersOfNaturalRootsLaw P)
    (D : DenominatorHeadHasItsMeaning I)
    (hPos : ∀ j : ℤ, I.lt 0 (j : K) → 0 < j)
    (hAny : ∀ u n p, P.powDefined u n → (¬ ∃ j : ℤ, n = j) → P.powDefined u p)
    (o : UnaryOperation) (T : K → K)
    (hOD : ∀ E e, DefinedWithPowers I P E (.app1 o e) ↔ DefinedWithPowers I P E e)
    (hOV : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e)) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.conditions
      (affineRootSource o) affineRootResult [("I1", affineRootTarget o)] [("I1", affineRootChange)] := by
  refine substitutionHoldsForAllExponents_of_local fun env hc t hF => ?_
  obtain ⟨dK, j, hJ⟩ := hc _ (List.mem_of_getElem? (i := 4) rfl)
  have hJ := (I.toInt?_eq _ _).1 hJ
  have hJ' : 0 < j := hPos j (by
    rw [← hJ]
    simpa only [evalWithPowers, Int.cast_zero] using (hc _ (List.mem_of_getElem? (i := 5) rfl)).2.2)
  let k := j.toNat
  have hk0 : k ≠ 0 := by dsimp [k]; omega
  have hk : evalWithPowers I P env affineRootIndex = (k : K) := by
    rw [hJ, ← Int.cast_natCast, Int.toNat_of_nonneg hJ'.le]
  have hK : (k : K) ≠ 0 := Nat.cast_ne_zero.2 hk0
  have hf := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 12) rfl))
  obtain ⟨-, m, hM0⟩ := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hM : env "m" = (m : K) := (I.toInt?_eq _ _).1 hM0
  let U := fun v : K => env "e" + env "f" * v
  let Y := fun v : K => P.pow (U v) (k : K)⁻¹
  have hEnv : ∀ E : String → K, E "n" = env "n" → DefinedWithPowers I P E affineRootIndex ∧
      evalWithPowers I P E affineRootIndex = (k : K) := by
    intro E hE
    simp only [affineRootIndex, DefinedWithPowers, evalWithPowers, Expr.args, DefinedArgumentsWithPowers,
      evalArgumentsWithPowers, hE, true_and] at dK hk ⊢
    exact ⟨dK, hk⟩
  have hU : ∀ v, DefinedWithPowers I P (Function.update env "x" v) (affineRootSource o) → P.powDefined (U v) (env "n") := by
    intro v hv
    simp only [affineRootSource, hOD, DefinedWithPowers, Expr.closed, Bool.false_eq_true, false_and, false_or,
      true_and, evalWithPowers, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true] at hv
    exact hv.2.1
  have hR : ∀ v, P.powDefined (U v) (env "n") → P.powDefined (U v) (k : K)⁻¹ := by
    intro v hv
    by_cases hn : ∃ n : ℤ, env "n" = n
    · obtain ⟨n, hn⟩ := hn
      have hq : evalWithPowers I P env (.var "n") = ((n : ℚ) : K) := by simpa [evalWithPowers] using hn
      have hnrat : ¬ConditionHoldsWithPowers I P env (.nrat (.var "n")) := fun h => h.2 ⟨n, hq⟩
      have e1 := ((hc _ (List.mem_of_getElem? (i := 6) rfl)).resolve_left hnrat).2.2
      have e2 := ((hc _ (List.mem_of_getElem? (i := 8) rfl)).resolve_left hnrat).2.2
      obtain ⟨_, eqD⟩ := D.evalWithPowers_denominator_eq_den (P := P) hq
      have e3 := e1.trans (e2.trans eqD)
      have hk1 : (k : K) = 1 := by simpa using hk.symm.trans e3
      rw [hk1, inv_one]
      simpa only [Int.cast_one] using L.pow.int_defined _ 1 (L.pow.ne_zero _ _ hv)
    · exact hAny _ _ _ hv hn
  have hChange : ∀ v, evalWithPowers I P (Function.update env "x" v) affineRootChange = Y v := by
    intro v
    obtain ⟨_, ek⟩ := hEnv (Function.update env "x" v) (Function.update_of_ne (by decide) _ _)
    simp only [affineRootChange, evalWithPowers, Function.update_self, Function.update_of_ne,
      String.reduceEq, ne_eq, not_false_eq_true, Int.cast_one, Int.cast_neg, one_mul, L.pow.pow_neg_one, Y, U]
    change P.pow _ (evalWithPowers I P (Function.update env "x" v) affineRootIndex)⁻¹ = _
    rw [ek]
  have hChangeD : ∀ v, P.powDefined (U v) (k : K)⁻¹ → DefinedWithPowers I P (Function.update env "x" v) affineRootChange := by
    intro v hv
    obtain ⟨dk, ek⟩ := hEnv (Function.update env "x" v) (Function.update_of_ne (by decide) _ _)
    refine ⟨⟨trivial, trivial, trivial⟩, ⟨trivial, dk, trivial, .inr ?_⟩, .inr ?_⟩
    · rw [ek]; exact L.pow.int_defined _ (-1) hK
    · simp only [evalWithPowers, Function.update_self, Function.update_of_ne, String.reduceEq,
        ne_eq, not_false_eq_true, Int.cast_one, Int.cast_neg, one_mul, L.pow.pow_neg_one]
      change P.powDefined (U v) (evalWithPowers I P (Function.update env "x" v) affineRootIndex)⁻¹
      rw [ek]; exact hv
  let F := fun v => env "g" + env "h" * v
  let W := fun v => P.pow (env "a" + env "b" * T (env "c" + env "d" * P.pow (U v) (env "n"))) (env "p")
  have hYk : ∀ v, P.powDefined (U v) (k : K)⁻¹ → Y v ^ k = U v := by
    intro v hz
    have h := (A.mul_int (U v) _ (k : ℤ) hz).2
    rw [Int.cast_natCast, inv_mul_cancel₀ hK, L.pow.pow_one, zpow_natCast] at h
    exact h.symm
  have hPoint : ∀ v, DefinedWithPowers I P (Function.update env "x" v) (affineRootSource o) →
      DefinedWithPowers I P (Function.update env "x" (Y v)) (affineRootTarget o) ∧
      evalWithPowers I P (Function.update env "x" (Y v)) (affineRootTarget o) =
        W v * ((Y v) ^ ((k : ℤ) - 1) * ((env "f") ^ m * (F v) ^ m)) := by
    intro v hv
    have hu := hU v hv
    have hz := hR v hu
    have hy : Y v ≠ 0 := A.ne_zero _ _ hz
    have hb := hYk v hz
    obtain ⟨dk, ek⟩ := hEnv (Function.update env "x" (Y v)) (Function.update_of_ne (by decide) _ _)
    change DefinedArgumentsWithPowers I P _ _ ∧ I.ext.fnDefined _ _ at dk
    change I.ext.fn _ _ = _ at ek
    obtain ⟨hyn, eyn⟩ := R (U v) (env "n") k hk0 hz hu
    change P.powDefined (Y v) ((k : K) * env "n") at hyn
    change P.pow (Y v) ((k : K) * env "n") = P.pow (U v) (env "n") at eyn
    have ed : (k : K) + -1 * 1 = (((k : ℤ) - 1 : ℤ) : K) := by push_cast; ring
    have hKpow : P.pow (Y v) (k : K) = U v := by
      rw [← Int.cast_natCast, L.pow.pow_int, zpow_natCast, hb]
    have eF : env "f" * env "g" + -1 * env "e" * env "h" + env "h" * U v = env "f" * F v := by
      dsimp [U, F]
      ring
    simp only [affineRootSource, affineRootTarget, hOD, hOV, DefinedWithPowers, evalWithPowers,
      Expr.closed, Bool.and_false, Bool.false_and, Bool.false_eq_true, false_and, false_or, true_and, and_true,
      Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
      Int.cast_neg, Int.cast_one] at hv ⊢
    rw [ek, eyn, ed, hKpow, eF, hM]
    refine ⟨⟨⟨⟨dk, hyn⟩, hv.2.2⟩, ⟨dk, L.pow.int_defined _ _ hy⟩, ⟨dk, by simpa only [Int.cast_natCast] using L.pow.int_defined _ (k : ℤ) hy⟩, ?_⟩, ?_⟩
    · exact L.pow.int_defined _ m (mul_ne_zero hf (L.pow.ne_zero _ _ hv.1))
    · simp only [L.pow.pow_int, mul_zpow, W, U]
  have ht := hR t (hU t hF.self_of_nhds)
  have hYS : HasStrictDerivAt Y ((k : K)⁻¹ * P.pow (U t) ((k : K)⁻¹ - 1) * env "f") t := by
    refine (L.pow.hasStrictDerivAt ht).comp t ?_
    simpa only [U, id_eq, mul_one] using ((hasStrictDerivAt_id t).const_mul (env "f")).const_add (env "e")
  let C : K := (k : K) * (P.pow (env "f") (env "m" + 1))⁻¹
  let V : K := (k : K)⁻¹ * P.pow (U t) ((k : K)⁻¹ - 1) * env "f"
  refine ⟨C, V, hF.mono (fun v hv => hChangeD v (hR v (hU v hv))), ?_, ?_, ?_, ?_, ?_⟩
  · exact hYS.congr_of_eventuallyEq (.of_forall fun v => (hChange v).symm)
  · exact mul_ne_zero (mul_ne_zero (inv_ne_zero hK) (A.ne_zero _ _ (L.pow.defined_of_eq_add_int (-1) ht (by push_cast; ring)))) hf
  · filter_upwards [hF] with v hv
    rw [hChange]
    exact (hPoint v hv).1
  · rw [hChange, (hPoint t hF.self_of_nhds).2]
    simp only [affineRootSource, hOV, evalWithPowers, Function.update_self, Function.update_of_ne,
      String.reduceEq, ne_eq, not_false_eq_true]
    change P.pow (F t) (env "m") * W t = _
    have hy : Y t ≠ 0 := A.ne_zero _ _ ht
    have hV : P.pow (U t) ((k : K)⁻¹ - 1) = Y t * (U t)⁻¹ := by
      rw [show (k : K)⁻¹ - 1 = (k : K)⁻¹ + ((-1 : ℤ) : K) by push_cast; ring,
        L.pow.pow_add_int _ _ _ (L.pow.ne_zero _ _ ht), zpow_neg_one]
    dsimp [C, V]
    rw [hV, hM, show (m : K) + 1 = ((m + 1 : ℤ) : K) by push_cast; rfl,
      L.pow.pow_int, L.pow.pow_int, zpow_add_one₀ hf, zpow_sub_one₀ hy, zpow_natCast, hYk t ht]
    have hf' := zpow_ne_zero m hf
    have hu' := L.pow.ne_zero _ _ ht
    field_simp
  · intro Φ v
    let E := assignmentWithSubstitutedIntegralValuesWithPowers I P env ["I1"] [("I1", affineRootChange)] Φ "x" v
    have hn' : E "n" = env "n" := by simp [E, assignmentWithSubstitutedIntegralValuesWithPowers]
    have hm' : E "m" = env "m" := by simp [E, assignmentWithSubstitutedIntegralValuesWithPowers]
    have hf' : E "f" = env "f" := by simp [E, assignmentWithSubstitutedIntegralValuesWithPowers]
    have hi : E "I1" = Φ "I1" (evalWithPowers I P (Function.update env "x" v) affineRootChange) := by
      simp [E, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]
    obtain ⟨dK, eK⟩ := hEnv E hn'
    have hpow : ∃ j : ℤ, E "m" + 1 = j := ⟨m + 1, by rw [hm', hM]; push_cast; rfl⟩
    obtain ⟨j, hj⟩ := hpow
    have hdef : P.powDefined (evalWithPowers I P E (.var "f"))
        (evalWithPowers I P E (.app2 .add (.var "m") (.int 1))) := by
      simp only [evalWithPowers, Int.cast_one, hf', hj]
      exact L.pow.int_defined _ j hf
    change DefinedWithPowers I P E affineRootResult ∧ evalWithPowers I P E affineRootResult = C * Φ "I1" _
    refine ⟨⟨⟨dK, ⟨⟨trivial, ⟨trivial, trivial⟩, .inr hdef⟩, trivial, .inr ?_⟩⟩, trivial⟩, ?_⟩
    · exact L.pow.int_defined _ (-1) (A.ne_zero _ _ hdef)
    · change evalWithPowers I P E affineRootIndex * P.pow (P.pow (E "f") (E "m" + (↑(1 : ℤ) : K))) (↑(-1 : ℤ) : K) * E "I1" = _
      simp only [Int.cast_one, Int.cast_neg]
      rw [eK, hf', hm', hi, L.pow.pow_neg_one]

/-- Instance: `a = b = d = e = f = g = h = m = p = x = 1`, `c = 0`, `n = 1/2`,
and both auxiliary functions take the value `2` at `n`. The affine base is `2` and the substituted variable is `√2`. -/
theorem rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE =>
    affine_root_sine_or_cosine_holds (InterpretationLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (PowersOfNaturalRootsLaw.realWithHeads E) (hE Heads.denominator (by simp [rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)
      (by
        intro j hj
        have hp := (FieldInterpretation.real_lt_ratCast_iff 0 (j : ℚ)).1 (by simpa [FieldInterpretation.withHeadInterpretation] using hj)
        exact_mod_cast hp)
      (fun _ _ _ hu hn => .inl (hu.resolve_right fun h => hn h.2))
      .sin _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = f = g = h = m = p = x = 1`, `c = 0`, `n = 1/2`,
and both auxiliary functions take the value `2` at `n`. The affine base is `2` and the substituted variable is `√2`. -/
theorem rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE =>
    affine_root_sine_or_cosine_holds (InterpretationLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (PowersOfNaturalRootsLaw.complexWithHeads E) (hE Heads.denominator (by simp [rubi04_01_12Rule085LinearPowerTimesPowerOfLinearInSinOfBinomialInLinearSubstitution.heads]) _ rfl)
      (by
        intro j hj
        have hp := (FieldInterpretation.complex_lt_ratCast_iff 0 (j : ℚ)).1 (by simpa [FieldInterpretation.withHeadInterpretation] using hj)
        exact_mod_cast hp)
      (fun _ _ _ hu hn => .inl (hu.resolve_right fun h => hn h.2))
      .sin _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = f = g = h = m = p = x = 1`, `c = 0`, `n = 1/2`,
and both auxiliary functions take the value `2` at `n`. The affine base is `2` and the substituted variable is `√2`. -/
theorem rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE =>
    affine_root_sine_or_cosine_holds (InterpretationLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
      (PowersOfNaturalRootsLaw.realWithHeads E) (hE Heads.denominator (by simp [rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)
      (by
        intro j hj
        have hp := (FieldInterpretation.real_lt_ratCast_iff 0 (j : ℚ)).1 (by simpa [FieldInterpretation.withHeadInterpretation] using hj)
        exact_mod_cast hp)
      (fun _ _ _ hu hn => .inl (hu.resolve_right fun h => hn h.2))
      .cos _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = f = g = h = m = p = x = 1`, `c = 0`, `n = 1/2`,
and both auxiliary functions take the value `2` at `n`. The affine base is `2` and the substituted variable is `√2`. -/
theorem rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads, Heads.denominator], fun E hE =>
    affine_root_sine_or_cosine_holds (InterpretationLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
      (PowersOfNaturalRootsLaw.complexWithHeads E) (hE Heads.denominator (by simp [rubi04_01_12Rule086LinearPowerTimesPowerOfLinearInCosOfBinomialInLinearSubstitution.heads]) _ rfl)
      (by
        intro j hj
        have hp := (FieldInterpretation.complex_lt_ratCast_iff 0 (j : ℚ)).1 (by simpa [FieldInterpretation.withHeadInterpretation] using hj)
        exact_mod_cast hp)
      (fun _ _ _ hu hn => .inl (hu.resolve_right fun h => hn h.2))
      .cos _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_12.StatedRules005To076
import Mathlib.Data.String.Basic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.GeneralRoot
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private abbrev reciprocalRootDen : Expr := denominatorHeadExpression (.var "m")
private abbrev reciprocalRootExponent : Expr := .app2 .mul (.int 1) (.pow reciprocalRootDen (.int (-1)))
private abbrev reciprocalRootBase : Expr := .app2 .mul (.var "e") (.var "x")
private abbrev reciprocalRootChange : Expr := .app2 .mul (.int 1)
  (.pow (.pow reciprocalRootBase reciprocalRootExponent) (.int (-1)))

private theorem eval_reciprocal_root_change {K : Type} [RCLike K]
    {I : FieldInterpretation K} {P : PowerExtension I} (A : PowerAlgebraLaws I P) (L : InterpretationLaws I P)
    (D : DenominatorHeadHasItsMeaning I) {q : ℚ} {env : String → K} (hq : env "m" = q) :
    (∀ x, evalWithPowers I P (Function.update env "x" x) reciprocalRootChange =
      (P.pow (env "e" * x) (q.den : K)⁻¹)⁻¹) ∧
    (∀ x, P.powDefined (env "e" * x) (env "m") →
      DefinedWithPowers I P (Function.update env "x" x) reciprocalRootChange) := by
  have hden : ∀ x : K, DefinedWithPowers I P (Function.update env "x" x) reciprocalRootDen ∧
      evalWithPowers I P (Function.update env "x" x) reciprocalRootDen = q.den :=
    fun x => D.evalWithPowers_denominator_eq_den (by rwa [Function.update_of_ne (by decide)])
  have hq0 : (q.den : K) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hE : ∀ x : K, evalWithPowers I P (Function.update env "x" x) reciprocalRootExponent = (q.den : K)⁻¹ := by
    intro x
    simp only [reciprocalRootExponent, evalWithPowers, L.pow.pow_neg_one, Int.cast_neg, Int.cast_one, one_mul]
    congr 1
    exact (hden x).2
  constructor
  · intro x
    simp only [reciprocalRootChange, evalWithPowers, L.pow.pow_neg_one, Int.cast_neg, Int.cast_one,
      one_mul, Function.update_of_ne (by decide : "e" ≠ "x"), Function.update_self]
    have h := hE x
    simp only [reciprocalRootExponent, evalWithPowers, L.pow.pow_neg_one, Int.cast_neg, Int.cast_one, one_mul] at h
    rw [h]
  · intro x h
    have hr := A.root_defined L.pow (hq ▸ h)
    refine ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨trivial, (hden x).1, trivial, .inr ?_⟩, .inr ?_⟩,
      trivial, .inr ?_⟩
    · apply L.pow.int_defined _ (-1)
      exact fun hz => hq0 ((hden x).2.symm.trans hz)
    · change P.powDefined (env "e" * x) (evalWithPowers I P (Function.update env "x" x) reciprocalRootExponent)
      rw [hE]; exact hr
    · apply L.pow.int_defined _ (-1)
      change P.pow (env "e" * x) (evalWithPowers I P (Function.update env "x" x) reciprocalRootExponent) ≠ 0
      rw [hE]; exact A.ne_zero _ _ hr

private abbrev reciprocalRootSource (o : UnaryOperation) : Expr :=
  (.app2 .mul (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 o (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n"))))))) (.var "p")))

private abbrev reciprocalRootTarget (o : UnaryOperation) : Expr :=
  (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 o (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.app2 .mul (.pow (.var "e") (.var "n")) (.pow (.var "x") (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.var "n")))) (.int (-1)))))))) (.var "p")) (.pow (.pow (.var "x") (.app2 .add (.app2 .mul (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")])) (.app2 .add (.var "m") (.int 1))) (.int 1))) (.int (-1))))

private abbrev reciprocalRootResult : Expr :=
  (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "m")]))) (.pow (.var "e") (.int (-1)))) (.var "I1"))

private theorem reciprocal_root_sine_or_cosine_holds
    {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (A : PowerAlgebraLaws I P) (D : DenominatorHeadHasItsMeaning I)
    (o : UnaryOperation) (T : K → K)
    (hOD : ∀ E e, DefinedWithPowers I P E (.app1 o e) ↔ DefinedWithPowers I P E e)
    (hOV : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e)) :
    SubstitutionHoldsForAllExponents I P "x" rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.conditions
      (reciprocalRootSource o) reciprocalRootResult [("I1", reciprocalRootTarget o)] [("I1", reciprocalRootChange)] := by
  refine substitutionHoldsForAllExponents_of_local (g := reciprocalRootChange) fun env hc t hF => ?_
  obtain ⟨q, hq⟩ := (hc _ (List.mem_of_getElem? (i := 4) rfl)).2
  obtain ⟨-, N, hN0⟩ := hc _ (List.mem_of_getElem? (i := 2) rfl)
  have hN : env "n" = (N : K) := (I.toInt?_eq _ _).1 hN0
  have he := env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 6) rfl))
  have hk : (q.den : K) ≠ 0 := Nat.cast_ne_zero.2 q.den_ne_zero
  have hd := eval_reciprocal_root_change A L D hq
  have hM : ∀ v, DefinedWithPowers I P (Function.update env "x" v) (reciprocalRootSource o) →
      P.powDefined (env "e" * v) (env "m") := by
    intro v h
    change DefinedWithPowers I P _ (.app2 .mul (.pow reciprocalRootBase (.var "m")) _) at h
    exact h.1.2.2.resolve_left fun h => by simpa [Expr.closed] using h.1
  let Y := fun x => P.pow (env "e" * x) (q.den : K)⁻¹
  have hr := fun v hv => IsRootSubstitutionAt.of_powDefined (g := reciprocalRootBase) L.pow A D hq
    (by decide : "m" ≠ "x") (by simpa [reciprocalRootBase, evalWithPowers] using hM v hv)
  have hrt := hr t hF.self_of_nhds
  have hY : HasStrictDerivAt Y ((q.den : K)⁻¹ * P.pow (env "e" * t) ((q.den : K)⁻¹ - 1) * env "e") t := by
    refine (L.pow.hasStrictDerivAt hrt.root_defined).comp t ?_
    simpa only [mul_one, id_eq, reciprocalRootBase, evalWithPowers, Function.update_of_ne (by decide : "e" ≠ "x"),
      Function.update_self] using (hasStrictDerivAt_id t).const_mul (env "e")
  have htY : Y t ≠ 0 := hrt.ne
  let C : K := -((q.den : K) * (env "e")⁻¹)
  let V : K := -(Y t ^ 2)⁻¹ * ((q.den : K)⁻¹ * P.pow (env "e" * t) ((q.den : K)⁻¹ - 1) * env "e")
  let J : ℤ := q.num + (q.den : ℤ) + 1
  let W := fun v => P.pow (env "a" + env "b" * T (env "c" + env "d" * P.pow v (env "n"))) (env "p")
  have hPoint : ∀ v, DefinedWithPowers I P (Function.update env "x" v) (reciprocalRootSource o) →
      DefinedWithPowers I P (Function.update env "x" (Y v)⁻¹) (reciprocalRootTarget o) ∧
      evalWithPowers I P (Function.update env "x" (Y v)⁻¹) (reciprocalRootTarget o) = W v * (Y v) ^ J := by
    intro v hv
    obtain ⟨hy, _, hden, hb, _, _, _, _⟩ := hr v hv
    change Y v ≠ 0 at hy
    change env "e" * v = Y v ^ q.den at hb
    obtain ⟨hD, eD⟩ := hden ((Y v)⁻¹)
    change DefinedArgumentsWithPowers I P _ _ ∧ I.ext.headDefined _ _ at hD
    change I.ext.head _ _ = _ at eD
    have hNj : (q.den : K) * env "n" = (((q.den : ℤ) * N : ℤ) : K) := by rw [hN]; push_cast; rfl
    have hMj : (q.den : K) * (env "m" + 1) + 1 = (J : K) := by
      change env "m" = (q : K) at hq
      rw [hq, Rat.cast_def]
      dsimp [J]
      push_cast
      field_simp
    have hPn := L.pow.int_defined _ N he
    have hZn := L.pow.int_defined _ ((q.den : ℤ) * N) (inv_ne_zero hy)
    have hZm := L.pow.int_defined _ J (inv_ne_zero hy)
    have hInner : P.pow (env "e") (env "n") * P.pow (Y v)⁻¹ ((q.den : K) * env "n") = (P.pow v (env "n"))⁻¹ := by
      rw [hNj, hN, L.pow.pow_int, L.pow.pow_int, L.pow.pow_int, inv_zpow,
        zpow_mul, zpow_natCast, ← hb, mul_zpow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (zpow_ne_zero _ he), one_mul]
    simp only [reciprocalRootSource, reciprocalRootTarget, hOD, hOV, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, false_and, false_or, true_and, and_true,
      Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq, not_false_eq_true,
      Int.cast_ofNat, Int.cast_neg, Int.cast_one, L.pow.pow_neg_one] at hv ⊢
    rw [eD, hInner, inv_inv, hMj]
    have hPne := A.ne_zero _ _ hv.2.1
    have hPn' := hN ▸ hPn
    refine ⟨⟨⟨⟨⟨hPn', hD, ?_⟩, .inr (by simpa only [Int.cast_neg, Int.cast_one] using L.pow.int_defined _ (-1) (inv_ne_zero hPne))⟩, hv.2.2⟩,
      ⟨⟨hD, hZm⟩, .inr (by simpa only [Int.cast_neg, Int.cast_one] using L.pow.int_defined _ (-1) (A.ne_zero _ _ hZm))⟩⟩, ?_⟩
    · rw [hNj]
      exact hZn
    · rw [L.pow.pow_int, inv_zpow, inv_inv]
  refine ⟨C, V, hF.mono (fun v hv => hd.2 v (hM v hv)), ?_, ?_, ?_, ?_, ?_⟩
  · exact ((hasStrictDerivAt_inv htY).comp t hY).congr_of_eventuallyEq (.of_forall fun v => (hd.1 v).symm)
  · exact mul_ne_zero (neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ htY)))
      (mul_ne_zero (mul_ne_zero (inv_ne_zero hk) (A.ne_zero _ _ (L.pow.defined_of_eq_add_int (-1) hrt.root_defined
        (by push_cast; ring)))) he)
  · filter_upwards [hF] with v hv
    rw [hd.1]
    exact (hPoint v hv).1
  · change _ = C * (evalWithPowers I P (Function.update env "x" (evalWithPowers I P (Function.update env "x" t) reciprocalRootChange))
        (reciprocalRootTarget o) * V)
    rw [hd.1, (hPoint t hF.self_of_nhds).2]
    have hp : P.pow (env "e" * t) (env "m") = Y t ^ q.num := hrt.pow
    have hw : P.pow (env "e" * t) ((q.den : K)⁻¹ - 1) = Y t * (Y t ^ q.den)⁻¹ := hrt.weight
    simp only [reciprocalRootSource, hOV, evalWithPowers, Function.update_self, Function.update_of_ne,
      String.reduceEq, ne_eq, not_false_eq_true]
    change P.pow (env "e" * t) (env "m") * W t = _
    dsimp [C, V]
    rw [hp, hw]
    change _ = -((q.den : K) * (env "e")⁻¹) * ((W t * (Y t) ^ (q.num + (q.den : ℤ) + 1)) * _)
    rw [zpow_add₀ htY, zpow_add₀ htY, zpow_natCast, zpow_one, pow_two]
    field_simp
  · intro Φ v
    let E := assignmentWithSubstitutedIntegralValuesWithPowers I P env ["I1"] [("I1", reciprocalRootChange)] Φ "x" v
    have hm : E "m" = env "m" := by simp [E, assignmentWithSubstitutedIntegralValuesWithPowers]
    have he' : E "e" = env "e" := by simp [E, assignmentWithSubstitutedIntegralValuesWithPowers]
    have hi : E "I1" = Φ "I1" (evalWithPowers I P (Function.update env "x" v) reciprocalRootChange) := by
      simp [E, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers]
    obtain ⟨df, ev⟩ := D.evalWithPowers_denominator_eq_den (P := P) (A := E) (hm.trans hq)
    change DefinedWithPowers I P E reciprocalRootResult ∧
      evalWithPowers I P E reciprocalRootResult = C * Φ "I1" _
    refine ⟨⟨⟨⟨trivial, df⟩, ⟨trivial, trivial, .inr ?_⟩⟩, trivial⟩, ?_⟩
    · rw [show evalWithPowers I P E (.var "e") = env "e" from he']
      exact L.pow.int_defined _ (-1) he
    · change ((-1 : ℤ) : K) * evalWithPowers I P E reciprocalRootDen * P.pow (E "e") ((-1 : ℤ) : K) * E "I1" = _
      simp only [Int.cast_neg, Int.cast_one]
      rw [ev, he', hi, L.pow.pow_neg_one, neg_one_mul, neg_mul]

/-- Instance: `a = b = d = e = p = 1`, `n = -1`, `c = 0`, `m = 1/2`, and `x = 1`.
The substituted variable is `1`, with nonzero derivative. -/
theorem rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator],
    fun E hE => reciprocal_root_sine_or_cosine_holds (InterpretationLaws.realWithHeads E)
      (PowerAlgebraLaws.real_with_heads E)
      (hE Heads.denominator (by simp [rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)
      .sin _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = p = 1`, `n = -1`, `c = 0`, `m = 1/2`, and `x = 1`.
The substituted variable is `1`, with nonzero derivative. -/
theorem rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads, Heads.denominator],
    fun E hE => reciprocal_root_sine_or_cosine_holds (InterpretationLaws.complexWithHeads E)
      (PowerAlgebraLaws.complex_with_heads E)
      (hE Heads.denominator (by simp [rubi04_01_12Rule061XPowerTimesPowerOfLinearInSinOfBinomialSubstitution.heads]) _ rfl)
      .sin _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = p = 1`, `n = -1`, `c = 0`, `m = 1/2`, and `x = 1`.
The substituted variable is `1`, with nonzero derivative. -/
theorem rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator],
    fun E hE => reciprocal_root_sine_or_cosine_holds (InterpretationLaws.realWithHeads E)
      (PowerAlgebraLaws.real_with_heads E)
      (hE Heads.denominator (by simp [rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)
      .cos _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

/-- Instance: `a = b = d = e = p = 1`, `n = -1`, `c = 0`, `m = 1/2`, and `x = 1`.
The substituted variable is `1`, with nonzero derivative. -/
theorem rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads, Heads.denominator],
    fun E hE => reciprocal_root_sine_or_cosine_holds (InterpretationLaws.complexWithHeads E)
      (PowerAlgebraLaws.complex_with_heads E)
      (hE Heads.denominator (by simp [rubi04_01_12Rule062XPowerTimesPowerOfLinearInCosOfBinomialSubstitution.heads]) _ rfl)
      .cos _ (fun _ _ => Iff.rfl) (fun _ _ => rfl)⟩

end OSR.Rubi

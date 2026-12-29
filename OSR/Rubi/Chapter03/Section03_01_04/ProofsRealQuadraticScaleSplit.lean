module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter03.Section03_01_04.StatedRules002To029AndUnreleasedRules024To027
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.RealArbitraryScaleSplit

@[expose] public section

/-! # Factor a real quadratic at the exact written scale-split domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The signed branch needs integral orders; on the positive branch the split order only needs a value. -/
def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit : CalculusRule := { rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting with
  id := "integration.rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit"
  legacyId := some "rubi:3 Logarithms/3.1.4 (f x)^m (d+e x^r)^q (a+b log(c x^n))^p:14"
  offCutComplex := []
  conditions := [.defined (.fn "k" (.args [(.var "q")])),
    .ne (.var "d") (.int 0),
    .or (.int (.var "q")) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "q")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "q")]))) (.or (.nint (.var "q")) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))))))), (.int 0)]) (.args [])))] }

noncomputable def rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit_holds_real : rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.HoldsForAllExponentsWithHeads rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.heads, Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.heads]) _ rfl
  refine reductionHoldsForAllExponents_of_locally_constant_factor (by decide) fun env hc t hF => ?_
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have K := PowerDerivativeLaws.realWithHeads E
  have hcList : ∀ cs : List Condition, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) →
      cs.Forall (ConditionHoldsWithPowers I P env) := by
    intro cs h
    exact List.forall_iff_forall_mem.mpr h
  have hcs := hcList _ hc
  clear hc
  simp [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, List.Forall, ConditionHoldsWithPowers, evalWithPowers,
    DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, intValue?_eq_some_iff] at hcs
  obtain ⟨hk, hd, hq, hk', hsign⟩ := hcs
  let d := env "d"
  let e := env "e"
  let q := env "q"
  let k := E.fn "k" [q]
  let V := fun x : ℝ => 1 + e * d⁻¹ * x ^ 2
  have hd' : d ≠ 0 := hd
  have huv (x : ℝ) : d + e * x ^ 2 = d * V x := by dsimp [V]; field_simp
  have hdom : ∀ᶠ x in 𝓝 t, P.powDefined (d * V x) q := hF.mono fun x hx => by
    have h : P.powDefined (d + e * x ^ 2) q := by
      simpa [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, DefinedWithPowers, evalWithPowers, K.pow_two] using hx.1.2
    rwa [huv] at h
  have not_k_int (hj : ¬ ∃ j : ℤ, k = j) : ¬ ∃ j : ℤ, I.toInt? k = some j :=
    fun ⟨j, h⟩ => hj ⟨j, (I.toInt?_eq _ _).1 h⟩
  have hs : ∀ᶠ x in 𝓝 t, 0 < d ∧ 0 < V x ∨ (∃ i : ℤ, q = i) ∧ (∃ j : ℤ, k = j) := by
    by_cases hi : ∃ i : ℤ, q = i
    · by_cases hj : ∃ j : ℤ, k = j
      · exact .of_forall fun x => .inr ⟨hi, hj⟩
      · have hdpos : 0 < d := hk'.resolve_left fun h => not_k_int hj h.2
        have ha := hsign.resolve_left (fun h => not_k_int hj h.2) |>.resolve_left (fun h => let ⟨j, hj⟩ := hi; h j ((I.toInt?_eq _ _).2 hj))
        have hp := (hA _ _).1 ha.2
        refine hF.mono fun x hx => .inl ⟨hdpos, ?_⟩
        obtain ⟨u, hu, hEq⟩ := hp x (by simpa [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, DefinedWithPowers, evalWithPowers] using hx) trivial
        have hEq' : d * V x = u := by
          rw [← huv]
          simpa [evalWithPowers, P, K.pow_two] using hEq
        exact pos_of_mul_pos_right (hEq'.symm ▸ hu) hdpos.le
    · have hdpos : 0 < d := hq.resolve_left fun ⟨j, hj⟩ => hi ⟨j, (I.toInt?_eq _ _).1 hj⟩
      exact hdom.mono fun x hx => .inl ⟨hdpos, pos_of_mul_pos_right (hx.resolve_right fun h => hi h.2) hdpos.le⟩
  have splitAt := (hs.and hdom).mono fun x h => real_scale_split_of_positive_or_integral h.1 h.2
  refine ⟨fun _ => d ^ q, hasDerivAt_const _ _, ?_, ?_⟩
  · have h := splitAt.self_of_nhds.2.2.2.2.2.2
    simp [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, evalWithPowers, evalArgumentsWithPowers,
      DefinedArgumentsWithPowers, K.pow_neg_one, K.pow_two, FieldInterpretation.withHeadInterpretation,
      realWithHeads_pow_eq, huv, ← show d = env "d" from rfl, ← show e = env "e" from rfl,
      ← show q = env "q" from rfl, ← show V t = 1 + e * d⁻¹ * t ^ 2 from rfl, h]
    ring
  · filter_upwards [hF, splitAt] with x hx hs
    simp [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
      K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, realWithHeads_pow_eq,
      -mul_inv_rev] at hx ⊢
    obtain ⟨hv, hdk, hu, hv', hv0, hconst, _⟩ := hs
    refine ⟨⟨⟨hx.1.1, .inl hd', hv⟩, hx.2⟩, ?_⟩
    refine ⟨?_, ?_⟩
    · exact ⟨⟨⟨hk, hdk⟩, hk, by rw [huv, realWithHeads_pow_defined_iff]; simpa only [PowerExtension.real, sub_eq_add_neg] using hu⟩,
        ⟨⟨.inl hd', hk, by rw [realWithHeads_pow_defined_iff]; simpa only [PowerExtension.real, sub_eq_add_neg] using hv'⟩, .inl (by simpa only [PowerExtension.real, sub_eq_add_neg] using hv0)⟩⟩
    · rw [huv]
      simpa only [sub_eq_add_neg] using hconst

/-- A nonintegral split of a constant positive quadratic, with nonintegral source order. -/
example :
    let env : String → ℝ := fun n => if n = "q" then 1/2 else if n = "e" ∨ n = "n" then 0 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 1/3, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.conditions ∧ TermIsDefined I P env rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit.body := by
  have hhalf : ∀ j : ℤ, (1/2 : ℝ) ≠ j := by
    intro j hj
    have h : (1 : ℤ) = 2*j := by exact_mod_cast (show (1 : ℝ) = 2 * (j : ℝ) by linarith)
    omega
  norm_num [rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewritingWithDefinedSplit, rubi03_01_04Rule020XPowerTimesQuadraticBinomialPowerTimesLinearInLogOfXPowerRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, hhalf]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads

/-!
# `x^m (a + b xⁿ)^p (c + d xⁿ)^q` for every exponent

RUBI's result `∫ x^(m + n (p + q)) (b + a x⁻ⁿ)^p (d + c x⁻ⁿ)^q dx` (1.1.3.4 #5) is printed for integers `p` and `q`. It holds for every exponent:

* `PositiveVariable`: over ℝ, where `x > 0`;
* `WithoutSignChange`: over ℝ, for the exponents for which nothing has to be left out;
* `AbsoluteBases`: over ℝ, for exponents that are not integers, with absolute values, for `x < 0`, too;
* `AwayFromBranchCuts`: over ℝ and ℂ, off the negative real axis, for `-1 ≤ n ≤ 1` and real coefficients.

Over ℂ the first three are refuted.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two integrands of the rule at a point near which the power of `x` moves out. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_at_point {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} 
    (A : PowerAlgebraLaws I P) (env : String → 𝕜) {t : 𝕜} (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined v (env "n") → TwoPowersMoveOut P v (env "n") (env "b" + env "a" * P.pow v (-env "n")) (env "p") (env "d" + env "c" * P.pow v (-env "n")) (env "q")) :
    ReductionAt I P env "x" rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.integrals t := by
  simp [ReductionAt, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨hX, hN, hB⟩, hN2, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ := fun x h => by simpa using A.mul_int x n (-1) h
  have e : ∀ (u v x : 𝕜), P.powDefined x n → u + v * P.pow x n = P.pow x n * (v + u * P.pow x (-n)) := fun u v x h => by
    have h0 := A.ne_zero _ _ h
    rw [(hn x h).2]; field_simp; ring
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v (n * (p + q)) ∧ P.powDefined (b + a * P.pow v (-n)) p ∧ P.powDefined (d + c * P.pow v (-n)) q ∧
      P.pow (a + b * P.pow v n) p * P.pow (c + d * P.pow v n) q =
        P.pow v (n * (p + q)) * (P.pow (b + a * P.pow v (-n)) p * P.pow (d + c * P.pow v (-n)) q) := by
    filter_upwards [h, hN, hB, hD] with v h1 h2 h3 h4
    have h5 := h1 h2 (e a b v h2 ▸ h3) (e c d v h2 ▸ h4)
    rwa [← e a b v h2, ← e c d v h2] at h5
  refine ⟨⟨⟨(hX.and key).mono fun v k => (A.add v m (n * (p + q)) k.1 k.2.1).1, hN.mono fun v k => (hn v k).1, key.mono fun v k => k.2.1⟩, hN.mono fun v k => (hn v k).1, key.mono fun v k => k.2.2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have k := key.self_of_nhds
  rw [(A.add t m (n * (p + q)) hX.self_of_nhds k.1).2, mul_assoc (P.pow t m) (P.pow (a + b * P.pow t n) p), k.2.2.2]
  ring

/-- The printed result holds for every exponent where `x > 0`. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable : CalculusRule := { rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.id ++ "PositiveVariable"
  conditions := [.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)),
    .or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.4 #5 for every exponent, where x > 0" }

/-- The heads `rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads]) (fun E env hcs t ht => ?_)
    fun E env _ t ht hF => ?_
  · have hx0 : ∀ v : ℝ, (Function.update env "x" v) "x" = v := fun v => by simp
    simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs ht ⊢
    generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
    obtain ⟨⟨hX, hN, hB⟩, -, hD⟩ := ht
    obtain ⟨s, hs, h1, h2⟩ := exists_pos_of_two_real_binomials hcs.1 hcs.2 hN hB hD
    refine ⟨s, hs, ?_⟩
    have hc : ContinuousAt (fun v : ℝ => v ^ n) s := Real.continuousAt_rpow_const _ _ (.inl hs.ne')
    have hp : ∀ᶠ v in 𝓝 s, 0 < v := lt_mem_nhds hs
    have g : ∀ {u w r : ℝ}, (0 < u + w * s ^ n ∨ u + w * s ^ n ≠ 0 ∧ ∃ k : ℤ, r = k) →
        ∀ᶠ v in 𝓝 s, 0 < u + w * v ^ n ∨ u + w * v ^ n ≠ 0 ∧ ∃ k : ℤ, r = k := fun {u w r} h => by
      have h3 : ContinuousAt (fun v : ℝ => u + w * v ^ n) s := continuousAt_const.add (continuousAt_const.mul hc)
      rcases h with h | h
      · exact (h3.eventually (lt_mem_nhds h)).mono fun v h => .inl h
      · exact (h3.eventually_ne h.1).mono fun v h4 => .inr ⟨h4, h.2⟩
    exact ⟨⟨hp.mono fun v h => .inl h, hp.mono fun v h => .inl h, g h1⟩, hp.mono fun v h => .inl h, g h2⟩
  · refine rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_at_point (PowerAlgebraLaws.real_with_heads E) env hF ?_
    filter_upwards [lt_mem_nhds ht] with v hv hN
    exact twoPowersMoveOut_real_values hN (.inr (.inl hv))

/-- The printed result holds without an exception over ℝ if `p` and `q` are integers, or if the integrand has no value for `x < 0`, or if `n` and
`n (p + q)` are even. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange : CalculusRule := { rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))) (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "q")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "m")) (.or (.nint (.var "n")) (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #5 for every exponent for which the powers of x keep their sign" }

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange.HoldsForAllExponents .real := by
  intro env hcs t hF
  refine rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_at_point PowerAlgebraLaws.real env hF ?_
  filter_upwards [hF] with v hv hN
  refine twoPowersMoveOut_real_values hN ?_
  rcases lt_or_ge 0 v with hv0 | hv0
  · exact .inr (.inl hv0)
  have even : ∀ {u : ℝ}, (∃ k : ℤ, u * 2⁻¹ = k) → ∃ k : ℤ, u = 2 * k := fun ⟨k, hk⟩ => ⟨k, by linarith⟩
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs hv hN
  have hhalf : PowerExtension.real.pow 2 (-1) = 2⁻¹ := by simpa using PowerExtension.real_pow_int 2 (-1)
  rw [hhalf] at hcs
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  have hN' : ∃ k : ℤ, n = k := (hN.resolve_left hv0.not_gt).2
  have hM' : ∃ k : ℤ, m = k := (hv.1.1.resolve_left hv0.not_gt).2
  have hN2 : ¬∀ k : ℤ, ¬n = k := fun h => hN'.elim h
  have hM2 : ¬∀ k : ℤ, ¬m = k := fun h => hM'.elim h
  simp only [hN2, hM2, false_or] at hcs
  by_cases hpq : (∃ k : ℤ, p = k) ∧ ∃ k : ℤ, q = k
  · exact .inl hpq
  have h1 : (∃ k : ℤ, n * 2⁻¹ = k) ∧ ∃ k : ℤ, n * (p + q) * 2⁻¹ = k := by tauto
  exact .inr (.inr ⟨even h1.1, even h1.2⟩)

/-- For exponents `p` and `q` that are not integers, over ℝ: the powers of the absolute values. The rule holds for `x < 0`, too. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases : CalculusRule := { rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p"), .nint (.var "q")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "q"))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #5 for exponents that are not integers, with absolute values" }

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq] at hcs hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨hX, hN, hB⟩, hN2, hD⟩ := hF
  have hn : ∀ x : ℝ, PowerExtension.real.powDefined x n → PowerExtension.real.powDefined x (-n) ∧ x ^ (-n) = (x ^ n)⁻¹ := fun x h => by
    have h1 := PowerAlgebraLaws.real.mul_int x n (-1) h
    simp at h1
    exact h1
  have e : ∀ (u v x : ℝ), PowerExtension.real.powDefined x n → u + v * x ^ n = x ^ n * (v + u * x ^ (-n)) := fun u v x h => by
    have h0 := PowerAlgebraLaws.real.ne_zero _ _ h
    change x ^ n ≠ 0 at h0
    rw [(hn x h).2]; field_simp; ring
  have key : ∀ {u w r : ℝ}, (∀ k : ℤ, ¬r = k) → ∀ {v : ℝ}, PowerExtension.real.powDefined v n → PowerExtension.real.powDefined (u + w * v ^ n) r →
      0 < |v| ∧ 0 < |w + u * v ^ (-n)| ∧ (u + w * v ^ n) ^ r = |v| ^ (n * r) * |w + u * v ^ (-n)| ^ r := fun {u w r} hr {v} h1 h2 => by
    have h3 : 0 < u + w * v ^ n := (h2 : 0 < u + w * v ^ n ∨ _).resolve_right fun h => h.2.elim hr
    rw [e u w v h1] at h3 ⊢
    exact real_pow_mul_eq_abs h1 h3
  refine ⟨⟨⟨⟨hX, .of_forall fun _ => trivial, (hN.and hB).mono fun v k => .inl (key hcs.1 k.1 k.2).1⟩, ⟨hN.mono fun v k => (hn v k).1, .of_forall fun _ => trivial⟩, (hN.and hB).mono fun v k => .inl (key hcs.1 k.1 k.2).2.1⟩, ⟨hN.mono fun v k => (hn v k).1, .of_forall fun _ => trivial⟩, (hN.and hD).mono fun v k => .inl (key hcs.2 k.1 k.2).2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  have k1 := key hcs.1 hN.self_of_nhds hB.self_of_nhds
  have k2 := key hcs.2 hN.self_of_nhds hD.self_of_nhds
  change t ^ m * |t| ^ (n * (p + q)) * |b + a * t ^ (-n)| ^ p * |d + c * t ^ (-n)| ^ q = t ^ m * (a + b * t ^ n) ^ p * (c + d * t ^ n) ^ q
  rw [k1.2.2, k2.2.2, mul_add, Real.rpow_add k1.1]
  ring

/-- For `-1 ≤ n ≤ 1` and real coefficients the printed result holds for every exponent over ℂ, too, off the negative real axis. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n"),
    .or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)),
    .or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0)),
    .or (.ge (.var "a") (.int 0)) (.ge (.int 0) (.var "a")),
    .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b")),
    .or (.ge (.var "c") (.int 0)) (.ge (.int 0) (.var "c")),
    .or (.ge (.var "d") (.int 0)) (.ge (.int 0) (.var "d"))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.4 #5 for every exponent, for -1 ≤ n ≤ 1 and real coefficients, off the cut of the powers of x" }

/-- The heads `rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_real : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads], fun E hE => by
    obtain ⟨h1, h2⟩ := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable_holds_real.2 E hE
    have hc : ∀ env : String → ℝ, (∀ c ∈ rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) → ∀ c ∈ rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c := fun env h c hm => h c (by
      simp only [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto)
    exact ⟨fun env h => h1 env (hc env h), fun env h => h2 env (hc env h)⟩⟩

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_complex : rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_complex_of_reductionAt_slitPlane rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads]) fun E env hcs t ht hF => ?_
  refine rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_at_point (PowerAlgebraLaws.complex_with_heads E) env hF ?_
  simp only [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, List.forall_mem_cons] at hcs
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds ht] with v hv _
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hcs
  obtain ⟨ν, hν, h9, h10⟩ := exists_real_of_mem_Icc h1 h2
  refine PowerMovesOut.two (PowerAlgebraLaws.complex_with_heads E) ?_ ?_
  · exact powerMovesOut_complex_of_real_binomial hν hv h9 h10 (im_eq_zero_of_comparable h5) (im_eq_zero_of_comparable h6) (re_pos_or_re_pos_of_lt h3)
  · exact powerMovesOut_complex_of_real_binomial hν hv h9 h10 (im_eq_zero_of_comparable h7) (im_eq_zero_of_comparable h8) (re_pos_or_re_pos_of_lt h4)

/-- With `n = 4`, `p = 1/2`, (x^4)^(1/2) is the integrand. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample : String → ℂ := fun s => if s = "n" then 4 else if s = "p" then 2⁻¹ else if s = "b" ∨ s = "c" then 1 else 0

/-- At `x = 1 + 2 i` the two integrands have opposite signs. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_not_reductionAt {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : P.pow = fun u p => u ^ p) :
    ¬ReductionAt I P rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample "x" rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.integrals (1 + 2 * Complex.I) := by
  refine not_reductionAt_of_value_ne (by decide) ?_
  have e : (4 : ℂ) * 2⁻¹ = 2 := by norm_num
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, hP, e]
  exact fourth_power_root_ne

theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_eventually_defined {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (hP : ∀ u p, P.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) (hP' : P.pow = fun u p => u ^ p) :
    ∀ᶠ v in 𝓝 (1 + 2 * Complex.I), DefinedWithPowers I P (Function.update rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample "x" v) rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body := by
  filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
  simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, DefinedWithPowers, evalWithPowers, hP, hP', h.2]
  have h4 : v ∈ Complex.slitPlane ∨ ∃ k : ℤ, (4 : ℂ) = k := .inr ⟨4, by norm_num⟩
  exact ⟨⟨.inr ⟨0, by simp⟩, h4, .inl h.1⟩, h4⟩

/-- Over ℂ, at `n = 4`, `p = 1/2`, `b = c = 1`, the others `0`, and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new integrand is `-3 + 4 i`. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable_not_holds_complex : ¬rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <|
  not_holdsOffAllCutsWithHeads_complex_of_not_reductionAt rfl rfl rfl rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample (t := 1 + 2 * Complex.I) (by simp [Complex.mem_slitPlane_iff])
    fun E => ⟨by
      simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariable, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
      rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_not_reductionAt rfl⟩

/-- Over ℂ, at `n = 4`, `p = 1/2`, `b = c = 1`, the others `0`, and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new integrand is `-3 + 4 i`. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange_not_holds_complex : ¬rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_not_reductionAt rfl (h rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample ?_ (1 + 2 * Complex.I) (rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl))
  have h1 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 2
      (by norm_num [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  have h2 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample
      (.int (.app2 .mul (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))) (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 1
      (by norm_num [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  simp only [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingWithoutSignChange, List.forall_mem_cons]
  exact ⟨.inr (.inr (.inr h1)), .inr (.inr (.inr h2)), .inr (.inr (.inr h1)), .inr (.inr (.inr h2)), by simp⟩

/-- With `n = 1` and `p = 1/2` and `q = 1/2`, the integrand is a power of `x`. -/
def rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "n" ∨ s = "b" ∨ s = "d" then 1 else if s = "p" ∨ s = "q" then 2⁻¹ else 0

/-- Over ℂ, at `n = b = d = 1`, `p = q = 1/2`, the others `0`, and `x = i`: the integrand is `i`, the new integrand is `1`. -/
theorem rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases_not_holds_complex : ¬rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting.body)
    (H := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.app2 .add (.var "p") (.var "q"))))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "q")))) (t := Complex.I) (by decide) ?_ (h rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample ?_ Complex.I ?_)
  · have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
    simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, evalWithPowers, hP, ha, root_I_mul_self]
    exact fun h => by simpa using congrArg Complex.re h
  · simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    simp [rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule005XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv]

end OSR.Rubi

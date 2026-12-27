module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules001To056AndVersion4_16Rules002To052
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PositivePoints

/-!
# `(a + b xⁿ)^p` for every exponent

The rule 1.1.3.1 #35 of Rubi 4.17.3.0 is `∫ (a + b x^n)^p dx = ∫ x^(n p) (b + a x⁻ⁿ)^p dx` for an integer `p`. It holds for every exponent:

* `PositiveVariable`: over ℝ, where `x > 0`;
* `WithoutSignChange`: over ℝ, for the exponents for which nothing has to be left out;
* `AbsoluteBases`: over ℝ, for a `p` that is no integer, with absolute values, for `x < 0`, too;
* `AwayFromBranchCuts`: over ℝ and ℂ, off the negative real axis, for `-1 ≤ n ≤ 1` and real coefficients.

Over ℂ the first three are refuted.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two integrands of the rule at a point near which the power of `x` moves out. -/
theorem rubi01_01_03_01Rule035BinomialPowerRewriting_at_point {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (A : PowerAlgebraLaws I P) (env : String → 𝕜) {t : 𝕜} (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_01Rule035BinomialPowerRewriting.body)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined v (env "n") → PowerMovesOut P v (env "n") (env "b" + env "a" * P.pow v (-env "n")) (env "p")) :
    ReductionAt I P env "x" rubi01_01_03_01Rule035BinomialPowerRewriting.body rubi01_01_03_01Rule035BinomialPowerRewriting.result rubi01_01_03_01Rule035BinomialPowerRewriting.integrals t := by
  simp [ReductionAt, rubi01_01_03_01Rule035BinomialPowerRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq] at hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hN, hB⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.powDefined x (-n) ∧ P.pow x (-n) = (P.pow x n)⁻¹ := fun x h => by simpa using A.mul_int x n (-1) h
  have e : ∀ x : 𝕜, P.powDefined x n → a + b * P.pow x n = P.pow x n * (b + a * P.pow x (-n)) := fun x h => by
    have h0 := A.ne_zero _ _ h
    rw [(hn x h).2]; field_simp; ring
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v (n * p) ∧ P.powDefined (b + a * P.pow v (-n)) p ∧
      P.pow (a + b * P.pow v n) p = P.pow v (n * p) * P.pow (b + a * P.pow v (-n)) p := by
    filter_upwards [h, hN, hB] with v h1 h2 h3
    have h5 := h1 h2 (e v h2 ▸ h3)
    rwa [← e v h2] at h5
  refine ⟨⟨key.mono fun v k => k.1, hN.mono fun v k => (hn v k).1, key.mono fun v k => k.2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  exact key.self_of_nhds.2.2.symm

/-- The printed result holds for every exponent where `x > 0`. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable : CalculusRule := { rubi01_01_03_01Rule035BinomialPowerRewriting with
  id := rubi01_01_03_01Rule035BinomialPowerRewriting.id ++ "PositiveVariable"
  conditions := [.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #35 for every exponent, where x > 0" }

/-- The heads `rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable_holds_real : rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.heads]) (fun E env hcs t ht => ?_)
    fun E env _ t ht hF => ?_
  · have hx0 : ∀ v : ℝ, (Function.update env "x" v) "x" = v := fun v => by simp
    simp [rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable, rubi01_01_03_01Rule035BinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs ht ⊢
    generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
    obtain ⟨s, hs⟩ := exists_pos_near_of_two_real_binomials (e := 1) (f := 0) (r := 0) (.inr hcs) (.inr (.inl one_pos)) ht.1 ht.2 (.inl (by simp))
    exact ⟨s, hs.self_of_nhds.1, hs.mono fun v h => .inl h.1, hs.mono fun v h => h.2.1⟩
  · refine rubi01_01_03_01Rule035BinomialPowerRewriting_at_point (PowerAlgebraLaws.real_with_heads E) env hF ?_
    filter_upwards [lt_mem_nhds ht] with v hv hN
    exact powerMovesOut_real_values hN (.inr (.inl hv))

/-- The printed result holds without an exception over ℝ if `p` is an integer, or if the integrand has no value for `x < 0`, or if `n` and `n p` are even. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange : CalculusRule := { rubi01_01_03_01Rule035BinomialPowerRewriting with
  id := rubi01_01_03_01Rule035BinomialPowerRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1)))))),
    .or (.nint (.var "n")) (.or (.int (.var "p")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #35 for every exponent for which the powers of x keep their sign" }

theorem rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange_holds_real : rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange.HoldsForAllExponents .real := by
  intro env hcs t hF
  refine rubi01_01_03_01Rule035BinomialPowerRewriting_at_point PowerAlgebraLaws.real env hF ?_
  filter_upwards [hF] with v hv hN
  refine powerMovesOut_real_values hN ?_
  rcases lt_or_ge 0 v with hv0 | hv0
  · exact .inr (.inl hv0)
  have even : ∀ {u : ℝ}, (∃ k : ℤ, u * 2⁻¹ = k) → ∃ k : ℤ, u = 2 * k := fun ⟨k, hk⟩ => ⟨k, by linarith⟩
  simp [rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange, rubi01_01_03_01Rule035BinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs hv hN
  have hhalf : PowerExtension.real.pow 2 (-1) = 2⁻¹ := by simpa using PowerExtension.real_pow_int 2 (-1)
  rw [hhalf] at hcs
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  have hN' : ∃ k : ℤ, n = k := (hN.resolve_left hv0.not_gt).2
  have hN2 : ¬∀ k : ℤ, ¬n = k := fun h => hN'.elim h
  simp only [hN2, false_or] at hcs
  by_cases hp : ∃ k : ℤ, p = k
  · exact .inl hp
  exact .inr (.inr ⟨even (hcs.1.resolve_left hp), even (hcs.2.resolve_left hp)⟩)

/-- For an exponent `p` that is no integer, over ℝ: the powers of the absolute values. The rule holds for `x < 0`, too. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases : CalculusRule := { rubi01_01_03_01Rule035BinomialPowerRewriting with
  id := rubi01_01_03_01Rule035BinomialPowerRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  integrals := [("I1", (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p"))))]
  description := "Rubi 4.17.3.0 1.1.3.1 #35 for an exponent p that is no integer, with absolute values" }

theorem rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases_holds_real : rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases, rubi01_01_03_01Rule035BinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨hN, hB⟩ := hF
  have hn : ∀ x : ℝ, PowerExtension.real.powDefined x n → PowerExtension.real.powDefined x (-n) ∧ x ^ (-n) = (x ^ n)⁻¹ := fun x h => by
    have h1 := PowerAlgebraLaws.real.mul_int x n (-1) h
    simp at h1
    exact h1
  have key : ∀ {v : ℝ}, PowerExtension.real.powDefined v n → PowerExtension.real.powDefined (a + b * v ^ n) p →
      0 < |v| ∧ 0 < |b + a * v ^ (-n)| ∧ (a + b * v ^ n) ^ p = |v| ^ (n * p) * |b + a * v ^ (-n)| ^ p := fun {v} h1 h2 => by
    have h3 : 0 < a + b * v ^ n := (h2 : 0 < a + b * v ^ n ∨ _).resolve_right fun h => h.2.elim hcs
    have h0 := PowerAlgebraLaws.real.ne_zero _ _ h1
    change v ^ n ≠ 0 at h0
    have e : a + b * v ^ n = v ^ n * (b + a * v ^ (-n)) := by rw [(hn v h1).2]; field_simp; ring
    rw [e] at h3 ⊢
    exact real_pow_mul_eq_abs h1 h3
  refine ⟨⟨⟨.of_forall fun _ => trivial, (hN.and hB).mono fun v k => .inl (key k.1 k.2).1⟩, ⟨hN.mono fun v k => (hn v k).1, .of_forall fun _ => trivial⟩, (hN.and hB).mono fun v k => .inl (key k.1 k.2).2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  exact (key hN.self_of_nhds hB.self_of_nhds).2.2.symm

/-- For `-1 ≤ n ≤ 1` and real coefficients the printed result holds for every exponent over ℂ, too, off the negative real axis. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_03_01Rule035BinomialPowerRewriting with
  id := rubi01_01_03_01Rule035BinomialPowerRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n"),
    .or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0)),
    .or (.ge (.var "a") (.int 0)) (.ge (.int 0) (.var "a")),
    .or (.ge (.var "b") (.int 0)) (.ge (.int 0) (.var "b"))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.1 #35 for every exponent, for -1 ≤ n ≤ 1 and real coefficients, off the cut of the powers of x" }

/-- The heads `rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts_holds_real : rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.heads], fun E hE => by
    obtain ⟨h1, h2⟩ := rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable_holds_real.2 E hE
    have hc : ∀ env : String → ℝ, (∀ c ∈ rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c) → ∀ c ∈ rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) env c := fun env h c hm => h c (by
      simp only [rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable, rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      tauto)
    exact ⟨fun env h => h1 env (hc env h), fun env h => h2 env (hc env h)⟩⟩

theorem rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts_holds_complex : rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_complex_of_reductionAt_slitPlane rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts.heads]) fun E env hcs t ht hF => ?_
  refine rubi01_01_03_01Rule035BinomialPowerRewriting_at_point (PowerAlgebraLaws.complex_with_heads E) env hF ?_
  simp only [rubi01_01_03_01Rule035BinomialPowerRewritingAwayFromBranchCuts, List.forall_mem_cons] at hcs
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds ht] with v hv _
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  obtain ⟨h1, h2, h3, h5, h6⟩ := hcs
  obtain ⟨ν, hν, h9, h10⟩ := exists_real_of_mem_Icc h1 h2
  exact powerMovesOut_complex_of_real_binomial hν hv h9 h10 (im_eq_zero_of_comparable h5) (im_eq_zero_of_comparable h6) (re_pos_or_re_pos_of_lt h3)

/-- With `n = 4`, `p = 1/2`, `(x^4)^(1/2)` is the integrand. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample : String → ℂ := fun s => if s = "n" then 4 else if s = "p" then 2⁻¹ else if s = "b" then 1 else 0

/-- At `x = 1 + 2 i` the two integrands have opposite signs. -/
theorem rubi01_01_03_01Rule035BinomialPowerRewriting_not_reductionAt {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : P.pow = fun u p => u ^ p) :
    ¬ReductionAt I P rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample "x" rubi01_01_03_01Rule035BinomialPowerRewriting.body rubi01_01_03_01Rule035BinomialPowerRewriting.result rubi01_01_03_01Rule035BinomialPowerRewriting.integrals (1 + 2 * Complex.I) := by
  refine not_reductionAt_of_value_ne (by decide) ?_
  have e : (4 : ℂ) * 2⁻¹ = 2 := by norm_num
  simp [rubi01_01_03_01Rule035BinomialPowerRewriting, rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample, evalWithPowers, hP, e]
  exact fourth_power_root_ne

theorem rubi01_01_03_01Rule035BinomialPowerRewriting_eventually_defined {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (hP : ∀ u p, P.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) (hP' : P.pow = fun u p => u ^ p) :
    ∀ᶠ v in 𝓝 (1 + 2 * Complex.I), DefinedWithPowers I P (Function.update rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample "x" v) rubi01_01_03_01Rule035BinomialPowerRewriting.body := by
  filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
  simp [rubi01_01_03_01Rule035BinomialPowerRewriting, rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample, DefinedWithPowers, evalWithPowers, hP, hP', h.2]
  have h4 : v ∈ Complex.slitPlane ∨ ∃ k : ℤ, (4 : ℂ) = k := .inr ⟨4, by norm_num⟩
  exact ⟨h4, .inl h.1⟩

/-- Over ℂ, at `n = 4`, `p = 1/2`, `b = 1`, `a = 0`, and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new integrand is `-3 + 4 i`. -/
theorem rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable_not_holds_complex : ¬rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <|
  not_holdsOffAllCutsWithHeads_complex_of_not_reductionAt rfl rfl rfl rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample (t := 1 + 2 * Complex.I) (by simp [Complex.mem_slitPlane_iff])
    fun E => ⟨by
      simp [rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariable, rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
      rubi01_01_03_01Rule035BinomialPowerRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl, rubi01_01_03_01Rule035BinomialPowerRewriting_not_reductionAt rfl⟩

/-- Over ℂ, at `n = 4`, `p = 1/2`, `b = 1`, `a = 0`, and `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new integrand is `-3 + 4 i`. -/
theorem rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange_not_holds_complex : ¬rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_01Rule035BinomialPowerRewriting_not_reductionAt rfl (h rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample ?_ (1 + 2 * Complex.I) (rubi01_01_03_01Rule035BinomialPowerRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl))
  have h1 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 2
      (by norm_num [rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  have h2 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample
      (.int (.app2 .mul (.app2 .mul (.var "n") (.var "p")) (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 1
      (by norm_num [rubi01_01_03_01Rule035BinomialPowerRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  simp only [rubi01_01_03_01Rule035BinomialPowerRewritingWithoutSignChange, List.forall_mem_cons]
  exact ⟨.inr (.inr h1), .inr (.inr h2), by simp⟩

/-- With `n = 1` and `p = 1/2`, the integrand is a root of `x`. -/
def rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "n" ∨ s = "b" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `n = b = 1`, `p = 1/2`, `a = 0`, and `x = i`: the integrand is the root of `i`, the new integrand is `1`. -/
theorem rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases_not_holds_complex : ¬rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_01_03_01Rule035BinomialPowerRewriting.body)
    (H := (.app2 .mul (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "n") (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "x") (.app2 .mul (.int (-1)) (.var "n")))))) (.var "p")))) (t := Complex.I) (by decide) ?_ (h rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample ?_ Complex.I ?_)
  · have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
    simp [rubi01_01_03_01Rule035BinomialPowerRewriting, rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample, evalWithPowers, hP, ha]
    exact one_ne_root_I
  · simp [rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases, rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    simp [rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBases, rubi01_01_03_01Rule035BinomialPowerRewriting, rubi01_01_03_01Rule035BinomialPowerRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv]

end OSR.Rubi

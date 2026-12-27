module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules001To079AndVersion4_16Rules029To051
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PositivePoints

/-!
# `x^m (a + b xⁿ)^p (c + d x⁻ⁿ)^q` for every exponent

The rule 1.1.3.4 #79 of Rubi 4.17.3.0 is `∫ x^m (a + b x^n)^p (c + d x⁻ⁿ)^q dx = ∫ x^(m - n q) (a + b x^n)^p (d + c x^n)^q dx` for an integer `q`. It holds for every exponent:

* `PositiveVariable`: over ℝ, where `x > 0`;
* `WithoutSignChange`: over ℝ, for the exponents for which nothing has to be left out;
* `AbsoluteBases`: over ℝ, for a `q` that is no integer, with absolute values, for `x < 0`, too;
* `AwayFromBranchCuts`: over ℂ, off the negative real axis, for `-1 ≤ n ≤ 1` and real `c` and `d`.

Over ℂ the first three are refuted, and over ℝ the last one is.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two integrands of the rule at a point near which the power of `x` moves out of the second sum. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_at_point {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (env : String → 𝕜) {t : 𝕜} (hmn : env "mn" = -env "n") (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined v (env "n") → P.powDefined v (env "m") → PowerMovesOut P v (-env "n") (env "d" + env "c" * P.pow v (env "n")) (env "q")) :
    ReductionAt I P env "x" rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.integrals t := by
  simp [ReductionAt, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq, hmn] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨hM, hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : 𝕜, P.powDefined x n → P.pow x (-n) = (P.pow x n)⁻¹ := fun x h => by simpa using (L.alg.mul_int x n (-1) h).2
  have e : ∀ x : 𝕜, P.powDefined x n → c + d * P.pow x (-n) = P.pow x (-n) * (d + c * P.pow x n) := fun x h => by
    have h0 := L.alg.ne_zero _ _ h
    rw [hn x h]; field_simp; ring
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v (-n * q) ∧ P.powDefined (d + c * P.pow v n) q ∧
      P.pow (c + d * P.pow v (-n)) q = P.pow v (-n * q) * P.pow (d + c * P.pow v n) q := by
    filter_upwards [h, hN, hD, hM] with v h1 h2 h3 h4
    have h5 := h1 h2 h4 (e v h2 ▸ h3)
    rwa [← e v h2] at h5
  have key2 : ∀ᶠ v in 𝓝 t, P.powDefined v (m + -(n * q)) ∧ P.pow v (m + -(n * q)) = P.pow v m * P.pow v (-n * q) := by
    filter_upwards [hM, key] with v h1 h2
    have h3 := L.alg.add _ _ _ h1 h2.1
    rw [neg_mul] at h3 ⊢
    exact h3
  refine ⟨⟨⟨key2.mono fun v k => k.1, hN, hB⟩, hN, key.mono fun v k => k.2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  rw [key2.self_of_nhds.2, key.self_of_nhds.2.2]
  ring

/-- The printed result holds for every exponent where `x > 0`. The conditions leave a point there where the integrand has a value: `(1 - x)^(1/2) (1 - 1/x)^(1/2)` has one only for `x < 0`. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable : CalculusRule := { rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.id ++ "PositiveVariable"
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .or (.int (.var "p")) (.or (.gt (.var "a") (.int 0)) (.gt (.var "b") (.int 0))),
    .or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0)),
    .or (.int (.var "p")) (.or (.ge (.var "b") (.int 0)) (.or (.ge (.var "d") (.int 0)) (.gt (.app2 .mul (.var "a") (.var "c")) (.app2 .mul (.var "b") (.var "d")))))]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.4 #79 for every exponent, where x > 0" }

/-- The heads `rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable_holds_real : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads .real := .of_off_all_cuts_real <| by
  refine holdsOffAllCutsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads]) (fun E env hcs t ht => ?_)
    fun E env hcs t ht hF => ?_
  · have hx0 : ∀ v : ℝ, (Function.update env "x" v) "x" = v := fun v => by simp
    have L := InterpretationLaws.realWithHeads E
    simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs ht ⊢
    simp only [hcs.1] at ht ⊢
    generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
    obtain ⟨-, h1, h2, h3⟩ := hcs
    obtain ⟨⟨hM, hN, hB⟩, -, hD⟩ := ht
    have hn : ∀ x : ℝ, (PowerExtension.realWithHeads E).powDefined x n → (PowerExtension.realWithHeads E).pow x (-n) = (x ^ n)⁻¹ := fun x h => by
      have h4 := (L.alg.mul_int x n (-1) h).2
      push_cast at h4
      rw [mul_neg_one] at h4
      exact h4.trans (zpow_neg_one _)
    rw [hn t hN] at hD
    have h0 : t ^ n ≠ 0 := L.alg.ne_zero _ _ hN
    by_cases n0 : n = 0
    · subst n0
      have e1 : ∀ v : ℝ, (PowerExtension.realWithHeads E).pow v 0 = 1 := fun v => Real.rpow_zero v
      have e2 : t ^ (0 : ℝ) = 1 := Real.rpow_zero t
      simp only [e1, e2, neg_zero, inv_one] at hB hD ⊢
      have hp : ∀ᶠ v : ℝ in 𝓝 1, 0 < v := lt_mem_nhds one_pos
      exact ⟨1, one_pos, ⟨hp.mono fun v h => .inl h, hp.mono fun v h => .inl h, .of_forall fun _ => hB⟩, hp.mono fun v h => .inl h, .of_forall fun _ => hD⟩
    obtain ⟨z, z0, h4, h5⟩ := exists_pos_of_binomial_and_reciprocal_binomial h0 h1 h2
      (h3.imp id (Or.imp (fun h => h.elim le_of_lt fun h => h.ge) (Or.imp (fun h => h.elim le_of_lt fun h => h.ge) id))) hB hD
    have hs : 0 < z ^ n⁻¹ := Real.rpow_pos_of_pos z0 _
    have e : (z ^ n⁻¹) ^ n = z := Real.rpow_inv_rpow z0.le n0
    have hc : ContinuousAt (fun v : ℝ => v ^ n) (z ^ n⁻¹) := Real.continuousAt_rpow_const _ _ (.inl hs.ne')
    have hp : ∀ᶠ v in 𝓝 (z ^ n⁻¹), 0 < v := lt_mem_nhds hs
    have near : ∀ {f : ℝ → ℝ} {r : ℝ}, ContinuousAt f (z ^ n⁻¹) → (0 < f (z ^ n⁻¹) ∨ f (z ^ n⁻¹) ≠ 0 ∧ ∃ k : ℤ, r = k) →
        ∀ᶠ v in 𝓝 (z ^ n⁻¹), 0 < f v ∨ f v ≠ 0 ∧ ∃ k : ℤ, r = k := fun {f r} hf h => by
      rcases h with h | h
      · exact (hf.eventually (lt_mem_nhds h)).mono fun v h => .inl h
      · exact (hf.eventually_ne h.1).mono fun v h4 => .inr ⟨h4, h.2⟩
    have k1 := near (f := fun v => a + b * v ^ n) (r := p) (continuousAt_const.add (continuousAt_const.mul hc)) (by simpa only [e] using h4)
    have k2 := near (f := fun v => c + d * (v ^ n)⁻¹) (r := q) (continuousAt_const.add (continuousAt_const.mul (hc.inv₀ (by rw [e]; exact z0.ne')))) (by simpa only [e] using h5)
    refine ⟨z ^ n⁻¹, hs, ⟨hp.mono fun v h => .inl h, hp.mono fun v h => .inl h, k1⟩, hp.mono fun v h => .inl h, ?_⟩
    filter_upwards [hp, k2] with v h6 h7
    rw [hn v (.inl h6)]
    exact h7
  · have hmn : env "mn" = -env "n" := by
      simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
      exact hcs.1
    refine rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_at_point (InterpretationLaws.realWithHeads E) env hmn hF ?_
    filter_upwards [lt_mem_nhds ht] with v hv _ _
    exact powerMovesOut_real_values (.inl hv) (.inr (.inl hv))

/-- The printed result holds without an exception over ℝ if `q` is an integer, or if the integrand has no value for `x < 0`, or if `n` and `n q` are even. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange : CalculusRule := { rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.id ++ "WithoutSignChange"
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .or (.nint (.var "n")) (.or (.nint (.var "m")) (.or (.int (.var "q")) (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))))),
    .or (.nint (.var "n")) (.or (.nint (.var "m")) (.or (.int (.var "q")) (.int (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1)))))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #79 for every exponent for which the powers of x keep their sign" }

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange_holds_real : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs
  refine rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_at_point InterpretationLaws.real env hcs.1 hF ?_
  refine .of_forall fun v hN hM => ?_
  have hhalf : PowerExtension.real.pow 2 (-1) = 2⁻¹ := by simpa using PowerExtension.real_pow_int 2 (-1)
  rw [hhalf] at hcs
  have hcs := hcs.2
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  have hN' : 0 < v ∨ v ≠ 0 ∧ ∃ k : ℤ, -n = k := hN.imp id fun h => ⟨h.1, h.2.elim fun k hk => ⟨-k, by rw [hk]; push_cast; rfl⟩⟩
  refine powerMovesOut_real_values hN' ?_
  rcases lt_or_ge 0 v with hv0 | hv0
  · exact .inr (.inl hv0)
  have hN2 : ¬∀ k : ℤ, ¬n = k := fun h => (hN.resolve_left hv0.not_gt).2.elim h
  simp only [hN2, false_or] at hcs
  have hM2 : ¬∀ k : ℤ, ¬m = k := fun h => (hM.resolve_left hv0.not_gt).2.elim h
  simp only [hM2, false_or] at hcs
  by_cases hq : ∃ k : ℤ, q = k
  · exact .inl hq
  obtain ⟨k, hk⟩ := hcs.1.resolve_left hq
  obtain ⟨l, hl⟩ := hcs.2.resolve_left hq
  exact .inr (.inr ⟨⟨-k, by push_cast; linarith⟩, ⟨-l, by push_cast; linarith⟩⟩)

/-- For an exponent `q` that is no integer, over ℝ: the powers of the absolute values. The rule holds for `x < 0`, too. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases : CalculusRule := { rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteBases"
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .nint (.var "q")]
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.var "q"))))]
  description := "Rubi 4.17.3.0 1.1.3.4 #79 for an exponent q that is no integer, with absolute values" }

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases_holds_real : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases.HoldsForAllExponents .real := by
  intro env hcs t hF
  have L := InterpretationLaws.real
  simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, FieldInterpretation.toInt?_eq] at hcs hF ⊢
  obtain ⟨hmn, hq⟩ := hcs
  simp only [hmn] at hF ⊢
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨⟨hM, hN, hB⟩, -, hD⟩ := hF
  have hn : ∀ x : ℝ, PowerExtension.real.powDefined x n → PowerExtension.real.powDefined x (-n) ∧ x ^ (-n) = (x ^ n)⁻¹ := fun x h => by
    have h1 := PowerAlgebraLaws.real.mul_int x n (-1) h
    simp at h1
    exact h1
  have key : ∀ {v : ℝ}, PowerExtension.real.powDefined v n → PowerExtension.real.powDefined (c + d * v ^ (-n)) q →
      0 < |v| ∧ 0 < |d + c * v ^ n| ∧ (c + d * v ^ (-n)) ^ q = |v| ^ (-n * q) * |d + c * v ^ n| ^ q := fun {v} h1 h2 => by
    have h3 : 0 < c + d * v ^ (-n) := (h2 : 0 < c + d * v ^ (-n) ∨ _).resolve_right fun h => h.2.elim hq
    have h0 := PowerAlgebraLaws.real.ne_zero _ _ h1
    change v ^ n ≠ 0 at h0
    have e : c + d * v ^ (-n) = v ^ (-n) * (d + c * v ^ n) := by rw [(hn v h1).2]; field_simp; ring
    rw [e] at h3 ⊢
    exact real_pow_mul_eq_abs (hn v h1).1 h3
  have K := (hN.and hD).mono fun v k => key k.1 k.2
  have k := K.self_of_nhds
  refine ⟨⟨⟨⟨hM, .of_forall fun _ => trivial, K.mono fun v k => .inl k.1⟩, hN, hB⟩, ⟨hN, .of_forall fun _ => trivial⟩, K.mono fun v k => .inl k.2.1⟩, fun Φ hΦ => hΦ.congr_deriv ?_⟩
  change t ^ m * |t| ^ (-(n * q)) * (a + b * t ^ n) ^ p * |d + c * t ^ n| ^ q = t ^ m * (a + b * t ^ n) ^ p * (c + d * t ^ (-n)) ^ q
  rw [k.2.2, neg_mul]
  ring

/-- For `-1 ≤ n ≤ 1` and real `c` and `d` the printed result holds for every exponent over ℂ, off the negative real axis. There is no condition on `a`, `b` and `p`. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting with
  id := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ge (.var "n") (.int (-1)),
    .ge (.int 1) (.var "n"),
    .or (.gt (.var "c") (.int 0)) (.gt (.var "d") (.int 0)),
    .or (.ge (.var "c") (.int 0)) (.ge (.int 0) (.var "c")),
    .or (.ge (.var "d") (.int 0)) (.ge (.int 0) (.var "d"))]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.3.4 #79 for every exponent, for -1 ≤ n ≤ 1 and real c and d, off the cut of the powers of x" }

/-- The heads `rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts_holds_complex : rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_complex_of_reductionAt_slitPlane rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads]) fun E env hcs t ht hF => ?_
  simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  refine rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_at_point (InterpretationLaws.complexWithHeads E) env hcs.1 hF ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds ht] with v hv _ _
  generalize env "m" = m, env "a" = a, env "b" = b, env "n" = n, env "p" = p, env "c" = c, env "d" = d, env "q" = q at *
  obtain ⟨-, h1, h2, h3, h5, h6⟩ := hcs
  obtain ⟨ν, hν, h9, h10⟩ := exists_real_of_mem_Icc h1 h2
  have h := powerMovesOut_complex_of_real_binomial (x := v) (a := c) (b := d) (n := -n) (p := q) (ν := -ν) (by rw [hν]; push_cast; rfl) hv (by linarith) (by linarith) (im_eq_zero_of_comparable h5) (im_eq_zero_of_comparable h6) (re_pos_or_re_pos_of_lt h3)
  rw [neg_neg] at h
  exact h

/-- With `n = 4`, `q = 1/2`, `a = c = 1` and the others `0`, the integrand is `1`. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample : String → ℂ := fun s => if s = "n" then 4 else if s = "mn" then -4 else if s = "q" then 2⁻¹ else if s = "a" ∨ s = "c" then 1 else 0

/-- At `x = 1 + 2 i` the two integrands have opposite signs. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_not_reductionAt {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : P.pow = fun u p => u ^ p) :
    ¬ReductionAt I P rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample "x" rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.result rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.integrals (1 + 2 * Complex.I) := by
  refine not_reductionAt_of_value_ne (by decide) ?_
  have e : (4 : ℂ) * 2⁻¹ = 2 := by norm_num
  have h0 : (1 + 2 * Complex.I) ^ 2 ≠ 0 := pow_ne_zero 2 fun h => by simpa using congrArg Complex.im h
  simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, hP, e, Complex.cpow_neg]
  intro h
  refine fourth_power_root_ne ?_
  rw [inv_mul_eq_one₀ h0] at h
  exact h

theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_eventually_defined {I : FieldInterpretation ℂ} {P : PowerExtension I}
    (hP : ∀ u p, P.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) :
    ∀ᶠ v in 𝓝 (1 + 2 * Complex.I), DefinedWithPowers I P (Function.update rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample "x" v) rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body := by
  filter_upwards [isOpen_ne.mem_nhds (show (1 + 2 * Complex.I) ≠ 0 from fun h => by simpa using congrArg Complex.im h)] with v h
  have k1 : ∃ k : ℤ, (4 : ℂ) = k := ⟨4, by norm_num⟩
  have k2 : ∃ k : ℤ, (-4 : ℂ) = k := ⟨-4, by norm_num⟩
  have k0 : ∃ k : ℤ, (0 : ℂ) = k := ⟨0, by simp⟩
  simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, DefinedWithPowers, evalWithPowers, hP, show v ≠ 0 from h, k1, k2, k0]

/-- Over ℂ, at `n = 4`, `q = 1/2`, `a = c = 1`, the others `0`, and `x = 1 + 2 i`: the integrand is `1`, the new integrand is `-1`. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable_not_holds_complex : ¬rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <|
  not_holdsOffAllCutsWithHeads_complex_of_not_reductionAt rfl rfl rfl rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample (t := 1 + 2 * Complex.I) (by simp [Complex.mem_slitPlane_iff])
    fun E => ⟨by
      simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariable, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
      rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_eventually_defined (fun _ _ => Iff.rfl), rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_not_reductionAt rfl⟩

/-- Over ℂ, at `n = 4`, `q = 1/2`, `a = c = 1`, the others `0`, and `x = 1 + 2 i`: the integrand is `1`, the new integrand is `-1`. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange_not_holds_complex : ¬rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  refine rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_not_reductionAt rfl (h rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample ?_ (1 + 2 * Complex.I) (rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting_eventually_defined fun _ _ => Iff.rfl))
  have h1 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample (.int (.app2 .mul (.var "n") (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 2
      (by norm_num [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  have h2 : ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample
      (.int (.app2 .mul (.app2 .mul (.var "n") (.var "q")) (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, PowerExtension.complex]) 1
      (by norm_num [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, evalWithPowers, PowerExtension.complex, Complex.cpow_neg_one])
  simp only [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingWithoutSignChange, List.forall_mem_cons]
  exact ⟨by simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingPositiveVariableSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers], .inr (.inr (.inr h1)), .inr (.inr (.inr h2)), by simp⟩

/-- With `n = a = d = 1`, `q = 1/2` and the others `0`, the integrand is a root of `1/x`. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "n" ∨ s = "a" ∨ s = "d" then 1 else if s = "mn" then -1 else if s = "q" then 2⁻¹ else 0

/-- Over ℂ, at `n = a = d = 1`, `q = 1/2`, the others `0`, and `x = -i`: the integrand is the root of `i`, the new integrand is `1`. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases_not_holds_complex : ¬rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| fun h => by
  have hx : -Complex.I ∈ Complex.slitPlane := by simp [Complex.mem_slitPlane_iff]
  have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting.body)
    (H := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "n")) (.var "q")))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "c") (.pow (.var "x") (.var "n"))))) (.var "q")))) (t := -Complex.I) (by decide) ?_ (h rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample ?_ (-Complex.I) ?_)
  · have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
    simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, evalWithPowers, hP, ha, Complex.cpow_neg_one]
    exact one_ne_root_I
  · simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds hx] with v hv
    have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBases, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv, Complex.cpow_neg_one]
    refine .inl ((Complex.mem_slitPlane_iff_arg).2 ⟨fun h => ?_, inv_ne_zero (Complex.slitPlane_ne_zero hv)⟩)
    rw [Complex.arg_inv, ite_eq_right (Complex.slitPlane_arg_ne_pi hv)] at h
    exact (Complex.neg_pi_lt_arg v).ne' (by linarith)

/-- The values for the counterexample over ℝ: `n = a = d = 1`, `c = 2`, `q = 1/2`, and the others `0`. -/
def rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCutsSample : String → ℝ := fun s => if s = "n" ∨ s = "a" ∨ s = "d" then 1 else if s = "c" then 2 else if s = "mn" then -1 else if s = "q" then 2⁻¹ else 0

/-- Over ℝ, at `n = a = d = 1`, `c = 2`, `q = 1/2`, the others `0`, and `x = -1`: the integrand is `1`, but the new integrand contains a root of `x`, which has no value. -/
theorem rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts_not_holds_real : ¬rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts.heads .real := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts_real <| by
  refine not_holdsOffAllCutsWithHeads_nil_real_of_not_reductionAt (functionsEqualOne ℝ) rfl rfl rfl rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCutsSample (t := -1) ?_ ?_ fun h => ?_
  · simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCutsSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · have hc : ContinuousAt (fun v : ℝ => 2 + v⁻¹) (-1) := continuousAt_const.add (continuousAt_inv₀ (by norm_num))
    filter_upwards [isOpen_ne.mem_nhds (show (-1 : ℝ) ≠ 0 by norm_num), hc.eventually (lt_mem_nhds (show (0 : ℝ) < 2 + (-1)⁻¹ by norm_num))] with v hv h1
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hP : (PowerExtension.realWithHeads (functionsEqualOne ℝ)).pow = fun u p => u ^ p := rfl
    have k1 : ∃ k : ℤ, (1 : ℝ) = k := ⟨1, by norm_num⟩
    have k2 : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩
    have k0 : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by simp⟩
    simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers, hD, hP, show v ≠ 0 from hv, k1, k2, k0, Real.rpow_neg_one, h1]
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have k3 : ¬∃ k : ℤ, (2 : ℝ)⁻¹ = k := fun ⟨k, hk⟩ => by
      have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rw [← hk]; norm_num
      have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
      omega
    have k4 : ¬∃ k : ℤ, -(2 : ℝ)⁻¹ = k := fun ⟨k, hk⟩ => k3 ⟨-k, by rw [Int.cast_neg, ← hk, neg_neg]⟩
    simp [rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCuts, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewriting, rubi01_01_03_04Rule079XPowerTimesTwoBinomialPowersRewritingAwayFromBranchCutsSample, DefinedWithPowers, evalWithPowers, hD] at h1
    exact h1.1.1.elim (fun h => absurd h (by norm_num)) k4

end OSR.Rubi

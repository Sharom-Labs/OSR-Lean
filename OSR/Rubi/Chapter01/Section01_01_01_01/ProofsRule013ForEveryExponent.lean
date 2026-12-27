module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_01.StatedRules002To038WithFunctionFactor
public import OSR.Toolkit.PowersOfXOutOfSums
import OSR.FractionalPower.PrincipalValues.RefutationsAtOnePoint
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ArbitraryFactor
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.WithoutHeads

/-!
# `u (e x)^m (a x^r + b x^s + c x^t + d x^q)^p` for every exponent

RUBI's result `1/e^(p r) ∫ u (e x)^(m + p r) (a + b x^(s - r) + c x^(t - r) + d x^(q - r))^p dx` (1.1.1.1 #13) is printed for an integer `p`. It holds for every
exponent:

* `PositiveVariable`: over ℝ, for `e > 0`, where `x > 0`;
* `WithoutSignChange`: over ℝ, for the exponents for which nothing has to be left out;
* `AbsoluteBases`: over ℝ, for an exponent that is not an integer, with absolute values, for `x < 0`, too;
* `AwayFromBranchCuts`: over ℝ and ℂ, off the negative real axis, for coefficients that are not negative and small exponents of `x`.

Over ℂ the first three are refuted. The last three also hold for every function `u(x)` in place of the constant `u`, the last one only over ℂ then.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The two integrands of the rule at a point near which the power of `x` moves out. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (env : String → 𝕜) {t : 𝕜} (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body)
    (hc : (∃ k : ℤ, env "p" * env "r" = k) ∨ I.lt 0 (env "e"))
    (hs : ∀ᶠ v in 𝓝 t, P.powDefined v (env "p" * env "r") → P.powDefined (env "e" * v) (env "p" * env "r"))
    (h : ∀ᶠ v in 𝓝 t, P.powDefined v (env "r") → PowerMovesOut P v (env "r") ((env "a") + (env "b") * P.pow v ((env "s") + -(env "r")) + (env "c") * P.pow v ((env "t") + -(env "r")) + (env "d") * P.pow v ((env "q") + -(env "r"))) (env "p")) :
    ReductionAt I P env "x" rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals t := by
  simp [ReductionAt, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "p" = p, env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, hB⟩ := hF
  have hE0 : ∀ᶠ v in 𝓝 t, P.powDefined v (s + -r) ∧ P.pow v s = P.pow v r * P.pow v (s + -r) := by
    filter_upwards [hR, hS0] with v h1 h2
    obtain ⟨h3, h4⟩ : P.powDefined v (-r) ∧ P.pow v (-r) = (P.pow v r)⁻¹ := by simpa using A.mul_int v r (-1) h1
    obtain ⟨h5, h6⟩ := A.add v _ _ h2 h3
    have h7 := A.ne_zero _ _ h1
    exact ⟨h5, by rw [h6, h4]; field_simp⟩
  have hE1 : ∀ᶠ v in 𝓝 t, P.powDefined v (t' + -r) ∧ P.pow v t' = P.pow v r * P.pow v (t' + -r) := by
    filter_upwards [hR, hS1] with v h1 h2
    obtain ⟨h3, h4⟩ : P.powDefined v (-r) ∧ P.pow v (-r) = (P.pow v r)⁻¹ := by simpa using A.mul_int v r (-1) h1
    obtain ⟨h5, h6⟩ := A.add v _ _ h2 h3
    have h7 := A.ne_zero _ _ h1
    exact ⟨h5, by rw [h6, h4]; field_simp⟩
  have hE2 : ∀ᶠ v in 𝓝 t, P.powDefined v (q + -r) ∧ P.pow v q = P.pow v r * P.pow v (q + -r) := by
    filter_upwards [hR, hS2] with v h1 h2
    obtain ⟨h3, h4⟩ : P.powDefined v (-r) ∧ P.pow v (-r) = (P.pow v r)⁻¹ := by simpa using A.mul_int v r (-1) h1
    obtain ⟨h5, h6⟩ := A.add v _ _ h2 h3
    have h7 := A.ne_zero _ _ h1
    exact ⟨h5, by rw [h6, h4]; field_simp⟩
  have key : ∀ᶠ v in 𝓝 t, P.powDefined v (p * r) ∧ P.powDefined (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) p ∧
      P.pow (a * P.pow v r + b * P.pow v s + c * P.pow v t' + d * P.pow v q) p = P.pow v (p * r) * P.pow (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) p := by
    filter_upwards [h, hR, hB, hE0, hE1, hE2] with v h1 h2 h3 g0 g1 g2
    have h4 : a * P.pow v r + b * P.pow v s + c * P.pow v t' + d * P.pow v q = P.pow v r * (a + b * P.pow v (s + -r) + c * P.pow v (t' + -r) + d * P.pow v (q + -r)) := by
      rw [g0.2, g1.2, g2.2]; ring
    have h5 := h1 h2 (h4 ▸ h3)
    rwa [← h4, mul_comm r p] at h5
  have hsc : ∀ᶠ v in 𝓝 t, P.powDefined (e * v) (m + p * r) ∧ P.powDefined e (p * r) ∧
      P.pow (e * v) (m + p * r) = P.pow (e * v) m * (P.pow e (p * r) * P.pow v (p * r)) := by
    filter_upwards [hX, hs, key] with v h1 h2 h3
    exact pow_mul_add_eq A hc h1 h3.1 h2
  have he := hsc.self_of_nhds.2.1
  have hne := A.ne_zero _ _ he
  refine ⟨⟨hsc.mono fun v k => k.1, ⟨⟨hE0.mono fun v k => k.1, hE1.mono fun v k => k.1⟩, hE2.mono fun v k => k.1⟩, key.mono fun v k => k.2.1⟩,
    fun Φ hΦ => ⟨⟨he, Or.inl hne⟩, ?_⟩⟩
  simp only [K.pow_neg_one]
  convert hΦ.const_mul ((P.pow e (p * r))⁻¹) using 1
  rw [hsc.self_of_nhds.2.2, key.self_of_nhds.2.2]
  generalize P.pow e (p * r) = E at hne ⊢
  field_simp

/-- The printed result holds for every exponent `p` where the powers of `x` keep their sign: the integrand has no value for `x < 0`, or
`r` and `p r` are even. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "WithoutSignChange"
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.nint (.var "m")) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.nint (.var "m")) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.gt (.var "e") (.int 0)) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.gt (.var "e") (.int 0)) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))))))))]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every exponent for which the powers of x keep their sign" }

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.HoldsForAllExponents .real := by
  intro env hcs t hF
  have even : ∀ {u : ℝ}, (∃ k : ℤ, u * 2⁻¹ = k) → ∃ k : ℤ, u = 2 * k := fun ⟨k, hk⟩ => ⟨k, by linarith⟩
  have hhalf : PowerExtension.real.pow 2 (-1) = 2⁻¹ := by simpa using PowerExtension.real_pow_int 2 (-1)
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs
  rw [hhalf] at hcs
  have he : env "e" ≠ 0 := by
    have h1 := hF.self_of_nhds
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers] at h1
    exact left_ne_zero_of_mul (PowerDerivativeLaws.real.ne_zero _ _ h1.1)
  refine rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point PowerDerivativeLaws.real PowerAlgebraLaws.real env hF hcs.1 (.of_forall fun v => powDefined_mul_real_values he hcs.1) ?_
  filter_upwards [hF] with v hv hN
  refine powerMovesOut_real_values hN ?_
  rcases lt_or_ge 0 v with hv0 | hv0
  · exact .inr (.inl hv0)
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers] at hv
  obtain ⟨-, hcs⟩ := hcs
  generalize env "u" = u, env "e" = e, env "m" = m, env "p" = p, env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, -⟩ := hv
  have g0 : ¬∀ k : ℤ, ¬r = k := fun h => ((hR.resolve_left hv0.not_gt).2).elim h
  have g1 : ¬∀ k : ℤ, ¬s = k := fun h => ((hS0.resolve_left hv0.not_gt).2).elim h
  have g2 : ¬∀ k : ℤ, ¬t' = k := fun h => ((hS1.resolve_left hv0.not_gt).2).elim h
  have g3 : ¬∀ k : ℤ, ¬q = k := fun h => ((hS2.resolve_left hv0.not_gt).2).elim h
  simp only [g0, g1, g2, g3, false_or] at hcs
  by_cases hp : ∃ k : ℤ, p = k
  · exact .inl hp
  have hem : ¬(0 < e ∧ ∀ k : ℤ, ¬m = k) := fun ⟨h1, h2⟩ =>
    ((hX : 0 < e * v ∨ _).resolve_left (mul_nonpos_of_nonneg_of_nonpos h1.le hv0).not_gt).2.elim h2
  have h1 : (∃ k : ℤ, r * 2⁻¹ = k) ∧ ∃ k : ℤ, p * r * 2⁻¹ = k := by
    obtain ⟨c1, c2, c3, c4⟩ := hcs
    by_cases h : 0 < e
    · exact ⟨(c1.resolve_left hp).resolve_left fun g => hem ⟨h, g⟩, (c2.resolve_left hp).resolve_left fun g => hem ⟨h, g⟩⟩
    · exact ⟨(c3.resolve_left hp).resolve_left h, (c4.resolve_left hp).resolve_left h⟩
  exact .inr (.inr ⟨even h1.1, mul_comm p r ▸ even h1.2⟩)

/-- `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange` for every function `u(x)`. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "WithoutSignChangeFunctionFactor"
  conditions := [.or (.int (.app2 .mul (.var "p") (.var "r"))) (.gt (.var "e") (.int 0)),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.nint (.var "m")) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.nint (.var "m")) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.gt (.var "e") (.int 0)) (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1)))))))))),
    .or (.nint (.var "r")) (.or (.nint (.var "s")) (.or (.nint (.var "t")) (.or (.nint (.var "q")) (.or (.int (.var "p")) (.or (.gt (.var "e") (.int 0)) (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))))))))]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every function u(x) and every exponent for which the powers of x keep their sign" }

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.heads .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {} (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_holds_real)

/-- For an exponent `p` that is not an integer, over ℝ: the powers of the absolute values. The rule holds for `x < 0`, too. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "AbsoluteBases"
  conditions := [.nint (.var "p")]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for an exponent that is not an integer, with absolute values" }

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "u" = u, env "e" = e, env "m" = m, env "p" = p, env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  obtain ⟨hX, ⟨⟨⟨hR, hS0⟩, hS1⟩, hS2⟩, hB⟩ := hF
  have hE0 : ∀ᶠ v in 𝓝 t, PowerExtension.real.powDefined v (s + -r) ∧ v ^ s = v ^ r * v ^ (s + -r) := by
    filter_upwards [hR, hS0] with v h1 h2
    have h3 := PowerAlgebraLaws.real.mul_int v r (-1) h1
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg, zpow_one] at h3
    obtain ⟨h5, h6⟩ := PowerAlgebraLaws.real.add v _ _ h2 h3.1
    have h7 := PowerAlgebraLaws.real.ne_zero _ _ h1
    refine ⟨h5, ?_⟩
    have h8 : v ^ (s + -r) = v ^ s * (v ^ r)⁻¹ := by
      change PowerExtension.real.pow v _ = PowerExtension.real.pow v _ * (PowerExtension.real.pow v _)⁻¹
      rw [h6, h3.2]
    change v ^ r ≠ 0 at h7
    rw [h8]; field_simp
  have hE1 : ∀ᶠ v in 𝓝 t, PowerExtension.real.powDefined v (t' + -r) ∧ v ^ t' = v ^ r * v ^ (t' + -r) := by
    filter_upwards [hR, hS1] with v h1 h2
    have h3 := PowerAlgebraLaws.real.mul_int v r (-1) h1
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg, zpow_one] at h3
    obtain ⟨h5, h6⟩ := PowerAlgebraLaws.real.add v _ _ h2 h3.1
    have h7 := PowerAlgebraLaws.real.ne_zero _ _ h1
    refine ⟨h5, ?_⟩
    have h8 : v ^ (t' + -r) = v ^ t' * (v ^ r)⁻¹ := by
      change PowerExtension.real.pow v _ = PowerExtension.real.pow v _ * (PowerExtension.real.pow v _)⁻¹
      rw [h6, h3.2]
    change v ^ r ≠ 0 at h7
    rw [h8]; field_simp
  have hE2 : ∀ᶠ v in 𝓝 t, PowerExtension.real.powDefined v (q + -r) ∧ v ^ q = v ^ r * v ^ (q + -r) := by
    filter_upwards [hR, hS2] with v h1 h2
    have h3 := PowerAlgebraLaws.real.mul_int v r (-1) h1
    simp only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, zpow_neg, zpow_one] at h3
    obtain ⟨h5, h6⟩ := PowerAlgebraLaws.real.add v _ _ h2 h3.1
    have h7 := PowerAlgebraLaws.real.ne_zero _ _ h1
    refine ⟨h5, ?_⟩
    have h8 : v ^ (q + -r) = v ^ q * (v ^ r)⁻¹ := by
      change PowerExtension.real.pow v _ = PowerExtension.real.pow v _ * (PowerExtension.real.pow v _)⁻¹
      rw [h6, h3.2]
    change v ^ r ≠ 0 at h7
    rw [h8]; field_simp
  have key : ∀ᶠ v in 𝓝 t, 0 < |v| ∧ 0 < |a + b * v ^ (s + -r) + c * v ^ (t' + -r) + d * v ^ (q + -r)| ∧ (a * v ^ r + b * v ^ s + c * v ^ t' + d * v ^ q) ^ p = |v| ^ (r * p) * |a + b * v ^ (s + -r) + c * v ^ (t' + -r) + d * v ^ (q + -r)| ^ p := by
    filter_upwards [hR, hB, hE0, hE1, hE2] with v h2 h3 g0 g1 g2
    have h5 : 0 < a * v ^ r + b * v ^ s + c * v ^ t' + d * v ^ q := (h3 : 0 < a * v ^ r + b * v ^ s + c * v ^ t' + d * v ^ q ∨ _).resolve_right fun h => h.2.elim hcs
    have h4 : a * v ^ r + b * v ^ s + c * v ^ t' + d * v ^ q = v ^ r * (a + b * v ^ (s + -r) + c * v ^ (t' + -r) + d * v ^ (q + -r)) := by
      rw [g0.2, g1.2, g2.2]; ring
    rw [h4] at h5 ⊢
    exact real_pow_mul_eq_abs h2 h5
  have tr : ∀ (f : ℝ → ℝ), ∀ᶠ v in 𝓝 t, FieldInterpretation.real.fnDefined UnaryOperation.abs (f v) := fun _ => .of_forall fun _ => trivial
  refine ⟨⟨⟨hX, tr _, key.mono fun v k => .inl k.1⟩, ⟨⟨⟨hE0.mono fun v k => k.1, hE1.mono fun v k => k.1⟩, hE2.mono fun v k => k.1⟩, tr _⟩, key.mono fun v k => .inl k.2.1⟩,
    fun Φ hΦ => hΦ.congr_deriv ?_⟩
  change u * (e * t) ^ m * |t| ^ (p * r) * |a + b * t ^ (s + -r) + c * t ^ (t' + -r) + d * t ^ (q + -r)| ^ p = u * (e * t) ^ m * (a * t ^ r + b * t ^ s + c * t ^ t' + d * t ^ q) ^ p
  rw [key.self_of_nhds.2.2, mul_comm r p]
  ring

/-- `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases` for every function `u(x)`. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "AbsoluteBasesFunctionFactor"
  conditions := [.nint (.var "p")]
  result := .var "I1"
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p"))))]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every function u(x) and an exponent that is not an integer, with absolute values" }

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor.heads .real :=
  holdsForAllExponentsWithHeads_real_of_constant_factor (u := "u") (by decide) {} (holdsForAllExponentsWithHeads_real_of_holds_f (by decide) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases_holds_real)

/-- Where `x > 0` and the sum is positive, the integrand has a value. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined_of_pos (E : HeadInterpretation ℝ) (env : String → ℝ) {y : ℝ} (he : 0 < env "e") (hy : 0 < y)
    (h : 0 < (env "a") * y ^ (env "r") + (env "b") * y ^ (env "s") + (env "c") * y ^ (env "t") + (env "d") * y ^ (env "q")) :
    ∀ᶠ v in 𝓝 y, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body := by
  have g : ∀ r : ℝ, ContinuousAt (fun v : ℝ => v ^ r) y := fun r => Real.continuousAt_rpow_const _ _ (.inl hy.ne')
  have hc : ContinuousAt (fun v : ℝ => (env "a") * v ^ (env "r") + (env "b") * v ^ (env "s") + (env "c") * v ^ (env "t") + (env "d") * v ^ (env "q")) y :=
    (((continuousAt_const.mul (g _)).add (continuousAt_const.mul (g _))).add (continuousAt_const.mul (g _))).add (continuousAt_const.mul (g _))
  filter_upwards [lt_mem_nhds hy, hc.eventually (lt_mem_nhds h)] with v h1 h2
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers]
  exact ⟨.inl (mul_pos he h1), ⟨⟨⟨.inl h1, .inl h1⟩, .inl h1⟩, .inl h1⟩, .inl h2⟩

/-- Over ℝ, for `e > 0` and `x > 0`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point_of_pos (E : HeadInterpretation ℝ) (env : String → ℝ) {t : ℝ} (he : 0 < env "e") (ht : 0 < t)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body) :
    ReductionAt (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env "x" rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals t := by
  refine rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) env hF (.inr he)
    (.of_forall fun v => powDefined_mul_real_values he.ne' (.inr he)) ?_
  filter_upwards [lt_mem_nhds ht] with v hv hN
  exact powerMovesOut_real_values hN (.inr (.inl hv))

/-- The printed result holds for every exponent where `x > 0`, for `e > 0` and if the first or the last coefficient is positive and `s` and `t` lie between `r` and `q`. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "PositiveVariable"
  conditions := [.gt (.var "e") (.int 0),
    .or (.gt (.var "a") (.int 0)) (.gt (.var "d") (.int 0)),
    .gt (.app2 .mul (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "s")))) (.int 0),
    .gt (.app2 .mul (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r"))) (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "t")))) (.int 0)]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every exponent, where x > 0" }

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.heads .real := by
  refine holdsForAllExponentsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.heads]) (fun E env hcs t ht => ?_)
    fun E env hcs t ht hF => ?_
  · simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
    obtain ⟨he, ha, h1, h2⟩ := hcs
    change 0 < env "e" at he
    change 0 < env "a" ∨ 0 < env "d" at ha
    change 0 < (env "s" + -env "r") * (env "q" + -env "s") at h1
    change 0 < (env "t" + -env "r") * (env "q" + -env "t") at h2
    have h3 : (0 < env "s" - env "r" ∧ 0 < env "q" - env "s" ∧ 0 < env "t" - env "r" ∧ 0 < env "q" - env "t") ∨
        (0 < env "r" - env "s" ∧ 0 < env "s" - env "q" ∧ 0 < env "r" - env "t" ∧ 0 < env "t" - env "q") := by
      rcases mul_pos_iff.1 h1 with h | h <;> rcases mul_pos_iff.1 h2 with h' | h'
      · exact .inl ⟨by linarith, by linarith, by linarith, by linarith⟩
      · linarith
      · linarith
      · exact .inr ⟨by linarith, by linarith, by linarith, by linarith⟩
    have key : ∃ y : ℝ, 0 < y ∧ 0 < (env "a") * y ^ (env "r") + (env "b") * y ^ (env "s") + (env "c") * y ^ (env "t") + (env "d") * y ^ (env "q") := by
      rcases ha with ha | ha
      · obtain ⟨y, h4, h5⟩ := exists_pos_of_extreme_term (b := env "b") (c := env "c") (d := env "d") (r := env "r") (s := env "s") (t := env "t") (q := env "q") ha
          (h3.imp (fun h => ⟨by linarith, by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith, by linarith⟩)
        exact ⟨y, h4, by linarith⟩
      · obtain ⟨y, h4, h5⟩ := exists_pos_of_extreme_term (b := env "a") (c := env "b") (d := env "c") (r := env "q") (s := env "r") (t := env "s") (q := env "t") ha
          (h3.symm.imp (fun h => ⟨by linarith, by linarith, by linarith⟩) fun h => ⟨by linarith, by linarith, by linarith⟩)
        exact ⟨y, h4, by linarith⟩
    obtain ⟨y, h4, h5⟩ := key
    exact ⟨y, h4, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined_of_pos E env he h4 h5⟩
  · simp only [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable, List.forall_mem_cons] at hcs
    have he := hcs.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at he
    exact rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point_of_pos E env he ht hF

/-- For `e > 0`, coefficients that are not negative, `r ≥ -1`, and `s`, `t` and `q` between `r` and the smaller of `1` and `r + 1`: the printed
result holds for every exponent `p` over ℂ, too, off the negative real axis. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "AwayFromBranchCuts"
  conditions := [.gt (.var "e") (.int 0),
    .ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "d") (.int 0),
    .ge (.var "r") (.int (-1)),
    .ge (.var "s") (.var "r"),
    .ge (.int 1) (.var "s"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "s"),
    .ge (.var "t") (.var "r"),
    .ge (.int 1) (.var "t"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "t"),
    .ge (.var "q") (.var "r"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "q")]
  offCutReal := [.var "x"]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every exponent, for coefficients that are not negative and exponents of x between -1 and 1, off the cut of the powers of x" }

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts_holds_real : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.heads .real := by
  refine holdsForAllExponentsWithHeads_real_of_reductionAt_pos rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.heads]) (fun E env hcs t ht => ?_)
    fun E env hcs t ht hF => ?_
  · simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] at hcs ht
    obtain ⟨he, ha, hb, hc, hd, -⟩ := hcs
    refine ⟨1, one_pos, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined_of_pos E env he one_pos ?_⟩
    simp only [Real.one_rpow, mul_one]
    replace ha : 0 ≤ env "a" := ha.elim (fun h : 0 < env "a" => h.le) fun h => h.symm.le
    replace hb : 0 ≤ env "b" := hb.elim (fun h : 0 < env "b" => h.le) fun h => h.symm.le
    replace hc : 0 ≤ env "c" := hc.elim (fun h : 0 < env "c" => h.le) fun h => h.symm.le
    replace hd : 0 ≤ env "d" := hd.elim (fun h : 0 < env "d" => h.le) fun h => h.symm.le
    refine lt_of_le_of_ne (by positivity) fun h0 => PowerDerivativeLaws.real.ne_zero _ _ ht.2.2 ?_
    have ha' : env "a" = 0 := by linarith
    have hb' : env "b" = 0 := by linarith
    have hc' : env "c" = 0 := by linarith
    have hd' : env "d" = 0 := by linarith
    simp [ha', hb', hc', hd']
  · simp only [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts, List.forall_mem_cons] at hcs
    have he := hcs.1
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at he
    exact rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point_of_pos E env he ht hF

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts_holds_complex : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.heads .complex := by
  refine holdsForAllExponentsWithHeads_complex_of_reductionAt_slitPlane rfl rfl rfl (by simp [AllHeadsHaveMeaning, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts.heads]) fun E env hcs t ht hF => ?_
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs
  obtain ⟨he, ha, hb, hc, hd, hr, hs1, hs2, hs3, ht1, ht2, ht3, hq1, hq2, hq3⟩ := hcs
  have he' : 0 < (env "e").re ∧ (env "e").im = 0 := ⟨he.2.2, he.2.1⟩
  refine rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_at_point (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) env hF (.inr he)
    (.of_forall fun v => powDefined_mul_complex_values he') ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds ht] with v hv _
  generalize env "u" = u, env "e" = e, env "m" = m, env "p" = p, env "a" = a, env "r" = r, env "b" = b, env "s" = s, env "c" = c, env "t" = t', env "d" = d, env "q" = q at *
  replace ha : 0 ≤ a.re ∧ a.im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge ha rfl
  replace hb : 0 ≤ b.re ∧ b.im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge hb rfl
  replace hc : 0 ≤ c.re ∧ c.im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge hc rfl
  replace hd : 0 ≤ d.re ∧ d.im = 0 := by simpa [and_comm] using im_eq_and_re_le_of_ge hd rfl
  obtain ⟨hr1, hr2⟩ := im_eq_and_re_le_of_ge hr (by simp)
  obtain ⟨hs4, hs5⟩ := im_eq_and_re_le_of_ge hs1 hr1
  have hs6 := (im_eq_and_re_le_of_ge hs2 hs4).2
  have hs7 := (im_eq_and_re_le_of_ge hs3 hs4).2
  have hs8 : s + -r = ((s.re - r.re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [hs4, hr1])
  simp only [Complex.neg_re, Complex.one_re, Complex.add_re] at hr2 hs5 hs6 hs7
  obtain ⟨ht4, ht5⟩ := im_eq_and_re_le_of_ge ht1 hr1
  have ht6 := (im_eq_and_re_le_of_ge ht2 ht4).2
  have ht7 := (im_eq_and_re_le_of_ge ht3 ht4).2
  have ht8 : t' + -r = ((t'.re - r.re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [ht4, hr1])
  simp only [Complex.one_re, Complex.add_re] at hr2 ht5 ht6 ht7
  obtain ⟨hq4, hq5⟩ := im_eq_and_re_le_of_ge hq1 hr1
  have hq6 := (im_eq_and_re_le_of_ge hq2 hq4).2
  have hq7 := (im_eq_and_re_le_of_ge hq3 hq4).2
  have hq8 : q + -r = ((q.re - r.re : ℝ) : ℂ) := Complex.ext (by simp [sub_eq_add_neg]) (by simp [hq4, hr1])
  simp only [Complex.one_re, Complex.add_re] at hr2 hq5 hq6 hq7
  have h0 := Complex.slitPlane_ne_zero hv
  have hD1 : 0 ≤ min 1 (1 - r.re) := le_min zero_le_one (by linarith)
  have hD2 : min 1 (1 - r.re) ≤ 1 := min_le_left _ _
  have hw := sector_width_lt hv hD1 hD2
  refine powerMovesOut_complex_of_isInSector (D := min 1 (1 - r.re)) (Complex.ext rfl hr1) hv hr2 hD1 hD2 (by linarith [min_le_right 1 (1 - r.re)]) ?_
  exact (((isInSector_const _ ha).add hw (isInSector_term h0 hb hs8 (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term h0 hc ht8 (by linarith) (le_min (by linarith) (by linarith)))).add hw (isInSector_term h0 hd hq8 (by linarith) (le_min (by linarith) (by linarith)))

/-- `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts` for every function `u(x)`, over ℂ. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor : CalculusRule := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor with
  id := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.id ++ "AwayFromBranchCutsFunctionFactor"
  conditions := [.gt (.var "e") (.int 0),
    .ge (.var "a") (.int 0),
    .ge (.var "b") (.int 0),
    .ge (.var "c") (.int 0),
    .ge (.var "d") (.int 0),
    .ge (.var "r") (.int (-1)),
    .ge (.var "s") (.var "r"),
    .ge (.int 1) (.var "s"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "s"),
    .ge (.var "t") (.var "r"),
    .ge (.int 1) (.var "t"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "t"),
    .ge (.var "q") (.var "r"),
    .ge (.int 1) (.var "q"),
    .ge (.app2 .add (.var "r") (.int 1)) (.var "q")]
  offCutComplex := [.var "x"]
  description := "Rubi 4.17.3.0 1.1.1.1 #13 for every function u(x) and every exponent, for coefficients that are not negative and exponents of x between -1 and 1, off the cut of the powers of x" }

/-- The heads `rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor` uses, with their registered meanings. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor.heads : List HeadSemantics := []

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor_holds_complex : rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor.heads .complex :=
  holdsForAllExponentsWithHeads_complex_of_constant_factor (u := "u") (r := { rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts with offCutReal := [] }) (by decide) {} rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCuts_holds_complex

/-- With `r = 4` and `p = 1/2`, `(x^4)^(1/2)` is the integrand. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample : String → ℂ := fun s => if s = "u" ∨ s = "e" ∨ s = "a" then 1 else if s = "r" then 4 else if s = "s" ∨ s = "t" then 2 else if s = "p" then 2⁻¹ else 0

/-- At `x = 1 + 2 i` the two integrands have opposite signs. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : P.pow = fun u p => u ^ p) :
    ¬ReductionAt I P rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample "x" rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.result rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.integrals (1 + 2 * Complex.I) := by
  refine not_reductionAt_of_value_ne' (fun Φ v => by simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, assignmentWithIntegralValues, hP]) ?_
  have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, hP, e]
  exact fourth_power_root_ne

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : ∀ u p, P.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) (hP' : P.pow = fun u p => u ^ p) :
    ∀ᶠ v in 𝓝 (1 + 2 * Complex.I), DefinedWithPowers I P (Function.update rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample "x" v) rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body := by
  filter_upwards [eventually_fourth_power_mem_slitPlane] with v h
  simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, DefinedWithPowers, evalWithPowers, hP, hP', h.2]
  exact ⟨.inr ⟨0, by simp⟩, ⟨⟨.inr ⟨4, by norm_num⟩, .inr ⟨2, by norm_num⟩⟩, .inr ⟨0, by simp⟩⟩, .inl h.1⟩

/-- Over ℂ, at `u = e = a = 1`, `r = 4`, `s = t = 2`, `p = 1/2`, the others `0`, `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable_not_holds_complex : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.heads .complex :=
  not_holdsForAllExponentsWithHeads_complex_of_not_reductionAt rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (t := 1 + 2 * Complex.I) (by simp [Complex.mem_slitPlane_iff])
    fun E => ⟨by
      norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
      rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt rfl⟩

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable_not_holds_with_principal_values : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.HoldsWithPrincipalValuesWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable.heads .complex :=
  not_holdsWithPrincipalValuesWithHeads_of_not_reductionAt rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (fun _ => by constants_off_cuts [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting]) (t := 1 + 2 * Complex.I) (by simp [Complex.mem_slitPlane_iff])
    fun E => ⟨by
      norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingPositiveVariable, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex],
      rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt rfl⟩

/-- The conditions of the two variants without a cut hold for the example. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold {I : FieldInterpretation ℂ} {P : PowerExtension I} (hP : ∀ u p, P.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k)) (hP' : P.pow = fun u p => u ^ p) :
    ∀ c ∈ rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.conditions, ConditionHoldsWithPowers I P rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample c := by
  have h0 : ConditionHoldsWithPowers I P rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (.int (.app2 .mul (.var "p") (.var "r"))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers]) 2 (by norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers])
  have h1 : ConditionHoldsWithPowers I P rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hP]) 2 (by norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, hP', Complex.cpow_neg_one])
  have h2 : ConditionHoldsWithPowers I P rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))) :=
    conditionHoldsWithPowers_int (by simp [DefinedWithPowers, evalWithPowers, hP]) 1 (by norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, hP', Complex.cpow_neg_one])
  simp only [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange, List.forall_mem_cons]
  exact ⟨.inl h0, .inr (.inr (.inr (.inr (.inr (.inr h1))))), .inr (.inr (.inr (.inr (.inr (.inr h2))))), .inr (.inr (.inr (.inr (.inr (.inr h1))))), .inr (.inr (.inr (.inr (.inr (.inr h2))))), by simp⟩

/-- Over ℂ, at `u = e = a = 1`, `r = 4`, `s = t = 2`, `p = 1/2`, the others `0`, `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_not_holds_complex : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange.HoldsForAllExponents .complex := fun h =>
  rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_not_reductionAt rfl (h rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) (1 + 2 * Complex.I) (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (fun _ _ => Iff.rfl) rfl))

/-- Over ℂ, at `u(x) = e = a = 1`, `r = 4`, `s = t = 2`, `p = 1/2`, the others `0`, `x = 1 + 2 i`: the integrand is `3 - 4 i`, the new one `-3 + 4 i`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor_not_holds_complex : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.heads .complex := by
  refine not_holdsForAllExponentsWithHeads_nil_complex_of_not_reductionAt (functionsEqualOne ℂ) rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (t := 1 + 2 * Complex.I)
    (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) ?_ ?_
  · refine (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (P := PowerExtension.complexWithHeads (functionsEqualOne ℂ)) (fun _ _ => Iff.rfl) rfl).mono fun v h => ?_
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers] at h
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers]
    exact ⟨⟨trivial, h.1⟩, h.2⟩
  · have hP : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow = fun u p => u ^ p := rfl
    have hu : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).ext.fn "u" l = 1 := fun _ => rfl
    refine not_reductionAt_of_value_ne' (fun Φ v => by simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, assignmentWithIntegralValues, hP]) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, hP, hu, e]
    exact fourth_power_root_ne

theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor_not_holds_with_principal_values : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.HoldsWithPrincipalValuesWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor.heads .complex := by
  refine not_holdsWithPrincipalValuesWithHeads_nil_of_not_reductionAt (functionsEqualOne ℂ) rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample (by constants_off_cuts [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting]) (t := 1 + 2 * Complex.I)
    (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChange_conditions_hold (fun _ _ => Iff.rfl) rfl) ?_ ?_
  · refine (rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting_eventually_defined (P := PowerExtension.complexWithHeads (functionsEqualOne ℂ)) (fun _ _ => Iff.rfl) rfl).mono fun v h => ?_
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, evalWithPowers] at h
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers]
    exact ⟨⟨trivial, h.1⟩, h.2⟩
  · have hP : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow = fun u p => u ^ p := rfl
    have hu : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).ext.fn "u" l = 1 := fun _ => rfl
    refine not_reductionAt_of_value_ne' (fun Φ v => by simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, assignmentWithIntegralValues, hP]) ?_
    have e : (2 : ℂ)⁻¹ * 4 = 2 := by norm_num
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingWithoutSignChangeFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingSample, evalWithPowers, hP, hu, e]
    exact fourth_power_root_ne

/-- With `r = -1` and `p = 1/2`, `(x⁻¹ + 2)^(1/2)` is the integrand: it has a value for `x < -1/2`, and the new integrand has none for `x < 0`. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingRealSample : String → ℝ := fun s => if s = "e" ∨ s = "a" then 1 else if s = "b" then 2 else if s = "r" then -1 else if s = "p" then 2⁻¹ else 0

/-- Over ℝ, at `u(x) = e = a = 1`, `b = 2`, `r = -1`, `p = 1/2`, the others `0`, and `x = -1`: the integrand is `1`, the new one has no value. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor_not_holds_real : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor.heads .real := by
  refine not_holdsForAllExponentsWithHeads_nil_real_of_not_reductionAt (functionsEqualOne ℝ) rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingRealSample (t := -1) ?_ ?_ fun h => ?_
  · norm_num [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingRealSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real]
  · filter_upwards [gt_mem_nhds (show (-1 : ℝ) < -2⁻¹ by norm_num)] with v hv
    have h0 : v ≠ 0 := by rintro rfl; norm_num at hv
    have h1 : 0 < v⁻¹ + 2 := by
      have h2 : -2 < v⁻¹ := by rw [lt_inv_of_neg (by norm_num) (hv.trans (by norm_num))]; convert hv using 1; norm_num
      linarith
    have hP : (PowerExtension.realWithHeads (functionsEqualOne ℝ)).pow = fun u p => u ^ p := rfl
    have hD : ∀ u p : ℝ, (PowerExtension.realWithHeads (functionsEqualOne ℝ)).powDefined u p ↔ 0 < u ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingRealSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, hP, hD, h0, Real.rpow_neg_one]
    have k0 : ∃ k : ℤ, (0 : ℝ) = k := ⟨0, by simp⟩
    exact ⟨⟨trivial, .inr k0⟩, ⟨.inr ⟨-1, by simp⟩, .inr k0⟩, .inl h1⟩
  · have h1 := (h.1 _ (List.mem_singleton_self _)).self_of_nhds
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAwayFromBranchCutsFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingRealSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers] at h1
    rcases h1.1.2 with h2 | ⟨-, k, hk⟩
    · norm_num at h2
    · have h3 : (2 * k : ℝ) = -1 := by rw [← hk]; norm_num
      have h4 : 2 * k = -1 := by exact_mod_cast h3
      omega

/-- With `r = 1` and `p = 1/2`, the root of `x` is the integrand. -/
def rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample : String → ℂ := fun s => if s = "u" ∨ s = "e" ∨ s = "a" ∨ s = "r" then 1 else if s = "p" then 2⁻¹ else 0

/-- Over ℂ, at `u = e = a = r = 1`, `p = 1/2`, the others `0`, and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases_not_holds_complex : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases.HoldsForAllExponents .complex := fun h => by
  refine not_reductionAt_of_value_ne (I := FieldInterpretation.complex) (P := PowerExtension.complex) (env := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample) (x := "x") (n := "I1") (F := rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting.body)
    (H := (.app2 .mul (.app2 .mul (.app2 .mul (.var "u") (.pow (.app2 .mul (.var "e") (.var "x")) (.var "m"))) (.pow (.app1 .abs (.var "x")) (.app2 .mul (.var "p") (.var "r")))) (.pow (.app1 .abs (.app2 .add (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.app2 .add (.var "s") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .add (.var "t") (.app2 .mul (.int (-1)) (.var "r")))))) (.app2 .mul (.var "d") (.pow (.var "x") (.app2 .add (.var "q") (.app2 .mul (.int (-1)) (.var "r"))))))) (.var "p")))) (t := Complex.I) (by decide) ?_ (h rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample ?_ Complex.I ?_)
  · have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    have ha : ∀ z, FieldInterpretation.complex.fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, evalWithPowers, hP, ha]
    exact one_ne_root_I
  · simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    have hD : ∀ u p : ℂ, PowerExtension.complex.powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) := fun _ _ => Iff.rfl
    have hP : PowerExtension.complex.pow = fun u p => u ^ p := rfl
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBases, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, DefinedWithPowers, evalWithPowers, hD, hP, hv]

/-- Over ℂ, at `u(x) = e = a = r = 1`, `p = 1/2`, the others `0`, and `x = i`: the integrand is a root of `i`, the new integrand is `1`. -/
theorem rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor_not_holds_complex : ¬rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor.HoldsForAllExponentsWithHeads rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor.heads .complex := by
  have hP : (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).pow = fun u p => u ^ p := rfl
  have hD : ∀ u p : ℂ, (PowerExtension.complexWithHeads (functionsEqualOne ℂ)).powDefined u p ↔ u ∈ Complex.slitPlane ∨ (u ≠ 0 ∧ ∃ k : ℤ, p = k) :=
    fun _ _ => Iff.rfl
  have ha : ∀ z, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).fn .abs z = (‖z‖ : ℂ) := fun _ => rfl
  have hu : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).ext.fn "u" l = 1 := fun _ => rfl
  have hu' : ∀ l, (FieldInterpretation.complex.withHeadInterpretation (functionsEqualOne ℂ)).ext.fnDefined "u" l := fun _ => trivial
  refine not_holdsForAllExponentsWithHeads_nil_complex_of_not_reductionAt (functionsEqualOne ℂ) rfl rfl rfl rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample (t := Complex.I) ?_ ?_ ?_
  · simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq, two_inv_ne_int]
  · filter_upwards [Complex.isOpen_slitPlane.mem_nhds (show Complex.I ∈ Complex.slitPlane by simp [Complex.mem_slitPlane_iff])] with v hv
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, hD, hP, hu', hv]
  · refine not_reductionAt_of_value_ne (by decide) ?_
    simp [rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingFunctionFactor, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewriting, rubi01_01_01_01Rule013FunctionTimesXPowerTimesPowerOfXPowerSumRewritingAbsoluteBasesSample, evalWithPowers, hP, ha, hu]
    exact one_ne_root_I

end OSR.Rubi

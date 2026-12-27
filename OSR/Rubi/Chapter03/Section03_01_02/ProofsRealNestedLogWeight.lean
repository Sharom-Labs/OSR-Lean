module

public import OSR.Rubi.Chapter03.Section03_01_02.ProofsRules007To011OfXPower
import OSR.Toolkit.WeightedIntegral

/-! # The logarithm can itself exclude the negative real axis -/

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem real_pow_defined_where_log_excludes_negative {x c n k : ℝ}
    (hx : PowerExtension.real.powDefined x n) (hlog : FieldInterpretation.real.lnDefined (c * x ^ n))
    (h : c * (-1 : ℝ) ^ n < 0) : PowerExtension.real.powDefined x k := by
  change 0 < c * x ^ n at hlog
  rcases hx with hx | ⟨hx, i, rfl⟩
  · exact Or.inl hx
  · refine Or.inl (lt_of_not_ge fun hn => ?_)
    have hn' : x < 0 := lt_of_le_of_ne hn hx
    simp only [Real.rpow_intCast] at hlog h
    have he : x ^ i = (-1 : ℝ) ^ i * (-x) ^ i := by
      rw [← mul_zpow]
      congr 1
      ring
    rw [he, ← mul_assoc] at hlog
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h.le (zpow_nonneg (neg_pos.mpr hn').le _))) hlog

def rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial : CalculusRule :=
  { rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting with
    id := "integration.rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial"
    legacyId := some "rubi:3 Logarithms/3.1.2 (d x)^m (a+b log(c x^n))^p:11"
    conditions := [.or (.int (.app2 .mul (.var "m") (.var "q")))
      (.or (.nint (.var "n")) (.or (.nint (.var "q"))
        (.or (.gt (.int 0) (.app2 .mul (.var "d") (.pow (.int (-1)) (.var "q"))))
          (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.int (-1)) (.var "n")))))))] }

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial_holds_real :
    rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial.HoldsForAllExponents .real := by
  let L := InterpretationLaws.real
  let C := OffCutPowers.real
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by decide) fun env hc x hF => ?_
  have hb := (L.conditionHoldsWithPowers_iff_conditionHolds env _).1 (hc _ (by simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial, List.mem_singleton]; rfl))
  simp only [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, L.evalWithPowers_eq_exprValue_and_defined_iff] at hF ⊢
  simp [TermIsDefined, exprValue, ConditionHolds, Expr.closed] at hb hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n,
    env "p" = p, env "q" = q at *
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩ := hF
  have h6 : PowerExtension.real.powDefined x (m * q) := by
    rcases hb with h | h | h | h | h
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inl h)
    · rcases C.all_or _ _ h3 with h7 | ⟨⟨k, h7⟩, -⟩
      · exact h7 _
      · exact absurd h7 (h k)
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inr (.inl (by simpa using h)))
    · exact C.pow_defined_of_pow_mul_pow_defined L h1 h2 (.inr (.inr h.2))
    · exact real_pow_defined_where_log_excludes_negative h3 h4 h.2
  have h7 := L.alg.ne_zero _ _ h6
  refine ⟨⟨⟨h1, h2⟩, h6, h7⟩, ⟨h6, ⟨h3, h4⟩, h5⟩, by field_simp, hasDerivAt_zero_nested_pow_ratio L h1 h2 h6⟩

/-- Here the negative axis is excluded by the logarithm, not by the powered weight. -/
def realNestedLogSample (s : String) : ℝ :=
  if s = "m" then 1 / 4 else if s = "q" then 2 else if s = "b" then 0 else 1

theorem rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial_instance :
    (∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial.conditions, ConditionHoldsWithPowers .real .real realNestedLogSample c) ∧
    (∀ᶠ x : ℝ in 𝓝 1, DefinedWithPowers .real .real (Function.update realNestedLogSample "x" x) rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial.body) ∧
    ¬ (∀ c ∈ rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate.conditions,
      ConditionHoldsWithPowers .real .real realNestedLogSample c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain rfl := List.mem_singleton.1 hc
    right; right; right; right
    norm_num [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, realNestedLogSample,
      FieldInterpretation.real, PowerExtension.real, Real.rpow_one, intValue?_eq_some_iff]
    exact ⟨1, by norm_num⟩
  · filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
    have hx' : 0 < x := hx
    have hs : 0 < x ^ (2 : ℝ) := Real.rpow_pos_of_pos hx' _
    norm_num [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingWithDefinedRealMonomial, rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewriting, realNestedLogSample,
      DefinedWithPowers, evalWithPowers, FieldInterpretation.real, PowerExtension.real, Real.rpow_one, hx', hs]
  · have hni : ∀ k : ℤ, (1 / 2 : ℝ) ≠ k := fun k hk => by
      have hk' : ((2 * k : ℤ) : ℝ) = 1 := by push_cast; linarith
      exact (show (2 * k : ℤ) ≠ 1 by omega) (by exact_mod_cast hk')
    norm_num [rubi03_01_02Rule011XPowerTimesPowerOfLinearInLogOfXPowerRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      realNestedLogSample, FieldInterpretation.real, PowerExtension.real, Real.rpow_two, intValue?_eq_some_iff, hni]

end OSR.Rubi

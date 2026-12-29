module
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_04.StatedRules065To103OfXPowerWithFurtherReductions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialPower

@[expose] public section
noncomputable section

/-! # Reciprocal trinomial powers on the positive real axis -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- A nonintegral written order of `x` forces a positive argument. -/
def rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument : CalculusRule :=
  { rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting with
    id := "integration.rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.4 (f x)^m (d+e x^n)^q (a+b x^n+c x^(2 n))^p:92"
    conditions := [.eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
      .eq (.var "mn2") (.app2 .mul (.int 2) (.var "mn")),
      .or (.nint (.var "n")) (.nint (.var "m"))] }

private theorem real_pos_of_power_nonintegral {x p : ℝ}
    (hp : ¬ ∃ j : ℤ, p = j) (h : PowerExtension.real.powDefined x p) : 0 < x :=
  h.resolve_right fun h => hp h.2

/-- The reversed polynomial differs by a positive scale; the remaining powers need no integer test. -/
private theorem reciprocal_trinomial_split {x m n p a b c : ℝ} (hx : 0 < x)
    (hQ : PowerExtension.real.powDefined (a + b * x ^ (-n) + c * x ^ (2 * -n)) p) :
    PowerExtension.real.powDefined (c + b * x ^ n + a * x ^ (2 * n)) p ∧
    x ^ m * (a + b * x ^ (-n) + c * x ^ (2 * -n)) ^ p =
      x ^ (m + -(2 * n * p)) * (c + b * x ^ n + a * x ^ (2 * n)) ^ p := by
  have hs : 0 < x ^ (-(2 * n)) := Real.rpow_pos_of_pos hx _
  have h : a + b * x ^ (-n) + c * x ^ (2 * -n) =
      x ^ (-(2 * n)) * (c + b * x ^ n + a * x ^ (2 * n)) := by
    rw [show 2 * n = n * 2 by ring, show 2 * -n = -(n * 2) by ring,
      Real.rpow_neg hx.le n, Real.rpow_neg hx.le (n * 2), Real.rpow_mul hx.le n 2, Real.rpow_two]
    have hne := (Real.rpow_pos_of_pos hx n).ne'
    field_simp
    ring
  rw [h] at hQ ⊢
  have hR : PowerExtension.real.powDefined (c + b * x ^ n + a * x ^ (2 * n)) p :=
    hQ.imp (pos_of_mul_pos_right · hs.le) (fun h => ⟨right_ne_zero_of_mul h.1, h.2⟩)
  refine ⟨hR, ?_⟩
  have hmul := ((MonomialLaws.realWithHeads HeadInterpretation.none).mul
    (u := x ^ (-(2 * n))) (v := c + b * x ^ n + a * x ^ (2 * n)) (p := p)
      ⟨.inl hs, rfl⟩ ⟨hR, rfl⟩).2
  change (x ^ (-(2 * n)) * (c + b * x ^ n + a * x ^ (2 * n))) ^ p = (x ^ (-(2 * n))) ^ p * (c + b * x ^ n + a * x ^ (2 * n)) ^ p at hmul
  rw [hmul, ← mul_assoc, ← Real.rpow_mul hx.le, ← Real.rpow_add hx, neg_mul]

theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument_holds_real :
    rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument.HoldsForAllExponents .real := by
  intro env hcs t hF
  simp [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument, rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, PowerExtension.real, intValue?_eq_some_iff] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e,
    env "m" = m, env "p" = p, env "q" = q, env "n" = n, env "mn" = mn, env "mn2" = mn2 at *
  obtain ⟨rfl, rfl, hh⟩ := hcs
  obtain ⟨⟨hX, hN, hD⟩, hM, hQ⟩ := hF
  have hp : ∀ᶠ x in 𝓝 t, 0 < x := by
    rcases hh with hh | hh
    · exact hN.mono fun _ h => real_pos_of_power_nonintegral (fun ⟨j, hj⟩ => hh j ((FieldInterpretation.real.toInt?_eq _ _).2 hj)) h
    · exact hX.mono fun _ h => real_pos_of_power_nonintegral (fun ⟨j, hj⟩ => hh j ((FieldInterpretation.real.toInt?_eq _ _).2 hj)) h
  have hR := (hp.and hQ).mono fun _ h => (reciprocal_trinomial_split (m := m) h.1 h.2).1
  refine ⟨⟨⟨hp.mono (fun _ h => .inl h), hN, hD⟩, ⟨⟨hN, hp.mono (fun _ h => .inl h)⟩, hR⟩⟩, fun Φ hΦ => ?_⟩
  convert hΦ using 1
  have he := (reciprocal_trinomial_split (m := m) hp.self_of_nhds hQ.self_of_nhds).2
  linear_combination (d + e * t ^ n) ^ q * he

/-- With `n=p=1/2` the source exists at `x=1` despite the nonintegral outer order. -/
theorem rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument_instance :
    let env : String → ℝ := fun k => if k = "p" ∨ k = "n" then 1/2 else if k = "mn" then -1/2 else if k = "mn2" then -1 else 1
    let r := rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real env r.body := by
  norm_num [rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewritingAtPositiveArgument, rubi01_02_03_04Rule102XPowerTimesBinomialPowerTimesTrinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, PowerExtension.real, intValue?_eq_some_iff, Real.one_rpow]
  intro j hInt
  have hj := (FieldInterpretation.real.toInt?_eq _ _).1 hInt
  have he : (1 : ℝ) = 2 * j := by linear_combination 2 * hj
  have : (1 : ℤ) = 2 * j := by exact_mod_cast he
  omega

end OSR.Rubi

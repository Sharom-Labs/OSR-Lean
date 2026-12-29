module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter03.Section03_05.StatedRules003To045
import OSR.Toolkit.EvenPower
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public noncomputable section

/-! # Factoring a real monomial from the written powered sum -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- A signed coordinate admits the extra nonintegral chart precisely when the
    inner order and the flattened order are both even. -/
private theorem real_monomial_product_power {x r p v : ℝ}
    (hr : RealPowerIsDefined x r) (hp : RealPowerIsDefined (x ^ r * v) p)
    (h : (∃ j : ℤ, p = j) ∨ 0 < x ∨ (∃ i : ℤ, r * 2⁻¹ = i) ∧ (∃ j : ℤ, p * r * 2⁻¹ = j)) :
    RealPowerIsDefined x (p * r) ∧ RealPowerIsDefined v p ∧
      (x ^ r * v) ^ p = x ^ (p * r) * v ^ p := by
  by_cases hi : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := hi
    refine ⟨by simpa only [mul_comm] using hr.mul_int j,
      .inr ⟨right_ne_zero_of_mul hp.ne_zero, j, rfl⟩, ?_⟩
    rw [Real.rpow_intCast, mul_zpow, ← Real.rpow_intCast (x ^ r), hr.zpow, Real.rpow_intCast v, mul_comm (j : ℝ) r]
  rcases h.resolve_left hi with hx | ⟨hr2, hp2⟩
  · have hrpos := Real.rpow_pos_of_pos hx r
    have hv := pos_of_mul_pos_right (hp.pos hi) hrpos.le
    exact ⟨.inl hx, .inl hv, by rw [Real.mul_rpow hrpos.le hv.le, ← Real.rpow_mul hx.le, mul_comm r p]⟩
  · have hx := rpow_pos_of_even hr.ne_zero (.inr hr2)
    have hv := pos_of_mul_pos_right (hp.pos hi) hx.le
    obtain ⟨hd, he⟩ := RealPowerIsDefined.rpow_rpow_of_rpow_pos (q := p) hr hx (fun _ _ _ => by
      obtain ⟨l, hl⟩ := hp2
      refine ⟨2*l, ?_, even_two_mul l⟩
      push_cast
      linear_combination 2 * hl)
    rw [mul_comm r p] at hd he
    exact ⟨hd, .inl hv, by rw [Real.mul_rpow hx.le hv.le, he]⟩

/-- At a negative coordinate a positive defined power has even integral order. -/
private theorem half_order_int_of_negative_base_pow_pos {x t : ℝ} (hx : x < 0)
    (hd : RealPowerIsDefined x t) (hp : 0 < x ^ t) : ∃ j : ℤ, t * 2⁻¹ = j := by
  obtain ⟨j, rfl⟩ := hd.exists_int_of_not_pos hx.not_gt
  have hj : Even j := by
    by_contra hn
    rw [RealPowerIsDefined.rpow_odd_of_neg_base hx (Int.not_even_iff_odd.1 hn)] at hp
    exact (neg_lt_zero.mpr (Real.rpow_pos_of_pos (neg_pos.mpr hx) _)).not_gt hp
  obtain ⟨k, hk⟩ := hj
  exact ⟨k, by rw [hk]; push_cast; ring⟩

/-- Conversely, on the literal source the domain and equality of the split imply
    one of the charts used by `real_monomial_product_power`. -/
private theorem real_monomial_product_power_only_if {x r p v : ℝ}
    (hr : RealPowerIsDefined x r) (hp : RealPowerIsDefined (x ^ r * v) p)
    (d₁ : RealPowerIsDefined x (p * r)) (d₂ : RealPowerIsDefined v p)
    (he : (x ^ r * v) ^ p = x ^ (p * r) * v ^ p) :
    (∃ j : ℤ, p = j) ∨ 0 < x ∨ (∃ i : ℤ, r * 2⁻¹ = i) ∧ (∃ j : ℤ, p * r * 2⁻¹ = j) := by
  by_cases hi : ∃ j : ℤ, p = j
  · exact .inl hi
  by_cases hx : 0 < x
  · exact .inr (.inl hx)
  have hxn : x < 0 := lt_of_le_of_ne (le_of_not_gt hx) hr.ne_zero
  have hv := d₂.pos hi
  have hd := hp.pos hi
  have h₁ := pos_of_mul_pos_left hd hv.le
  have h₂ := pos_of_mul_pos_left (he ▸ Real.rpow_pos_of_pos hd p) (Real.rpow_pos_of_pos hv p).le
  exact .inr (.inr ⟨half_order_int_of_negative_base_pow_pos hxn hr h₁,
    half_order_int_of_negative_base_pow_pos hxn d₁ h₂⟩)

/-- Factor the literal monomial at an integral outer order, on the positive
    source chart, or when the two monomial orders are even. -/
def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit : CalculusRule := { rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting with
  id := "integration.rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:45"
  conditions := [.or (.int (.var "p")) (.or (.nint (.var "r")) (.or (.int (.app2 .mul (.var "r") (.pow (.int 2) (.int (-1))))) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.var "x") (.app2 .mul (.int 0) (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "r"))) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))), (.int 0)]) (.args [])))),
    .or (.int (.var "p")) (.or (.nint (.var "r")) (.or (.int (.app2 .mul (.app2 .mul (.var "p") (.var "r")) (.pow (.int 2) (.int (-1))))) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.var "x") (.app2 .mul (.int 0) (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "r"))) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))), (.int 0)]) (.args []))))] }

noncomputable def rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit_holds_real : rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.HoldsForAllExponentsWithHeads rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.heads, Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.heads]) _ rfl
  have L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  have hdom := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF
  simp [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, evalWithPowers,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, TermIsDefined, exprValue, intValue?_eq_some_iff, L.pow.pow_neg_one] at hc
  have hxpos : ∀ bs as, E.pred Heads.differByPositiveReal.sym bs as →
      bs = evalBodiesAsFunctionsWithPowers I P env "x" (.args [(.app2 .add (.var "x") (.app2 .mul (.int 0) (.app2 .mul (.var "u") (.pow (.app2 .add (.app2 .mul (.var "a") (.pow (.var "x") (.var "m"))) (.app2 .mul (.app2 .mul (.var "b") (.pow (.var "x") (.var "r"))) (.pow (.app1 .ln (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))) (.var "q")))) (.var "p"))))), .int 0]) →
      as = [] → 0 < x := by
    rintro _ _ hh rfl rfl
    obtain ⟨y, hy, he⟩ := (hA _ _).1 hh x (by simpa [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit, rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, DefinedWithPowers] using hdom) trivial
    have he' : x = y := by simpa [evalWithPowers] using he
    exact he'.symm ▸ hy
  simp only [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit, rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, assignmentWithIntegrals, String.reduceEq, ite_true] at hF ⊢
  read_rule at hF ⊢
  generalize env "u" = u, env "a" = a, env "b" = b, env "c" = c, env "m" = m, env "n" = n, env "p" = p, env "q" = q, env "r" = r at *
  obtain ⟨⟨hm, hr, ⟨hn, hlog⟩, hq⟩, hp⟩ := hF
  have hs : (∃ j : ℤ, p = j) ∨ 0 < x ∨ (∃ i : ℤ, r * 2⁻¹ = i) ∧ (∃ j : ℤ, p * r * 2⁻¹ = j) := by
    by_cases hi : ∃ j : ℤ, p = j
    · exact .inl hi
    by_cases hx : 0 < x
    · exact .inr (.inl hx)
    obtain ⟨-, j, hj⟩ := hr.resolve_left hx
    refine .inr (.inr ⟨?_, ?_⟩)
    · rcases hc.1.resolve_left hi with hni | he | ha
      · exact (hni j hj).elim
      · exact he
      · exact (hx (hxpos _ _ ha.2 rfl rfl)).elim
    · rcases hc.2.resolve_left hi with hni | he | ha
      · exact (hni j hj).elim
      · exact he
      · exact (hx (hxpos _ _ ha.2 rfl rfl)).elim
  have shift := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + -1 * r)
    (r := P.pow x m * (P.pow x r)⁻¹) 1 (-1) 0 hm hr rfl (by push_cast; ring)
    (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one]; rfl)
  let v := a * P.pow x (m + -1 * r) + b * P.pow (I.ln (c * P.pow x n)) q
  have eq : P.pow x r * v = a * P.pow x m + b * P.pow x r * P.pow (I.ln (c * P.pow x n)) q := by
    have h0 : P.pow x r ≠ 0 := L.pow_ne hr
    have hshift : P.pow x (m + -1 * r) = P.pow x m * (P.pow x r)⁻¹ := shift.2
    dsimp only [v]
    rw [hshift]
    field_simp
  have hp' : RealPowerIsDefined (x ^ r * v) p := eq.symm ▸ hp
  obtain ⟨d1,d2,hval⟩ := real_monomial_product_power hr hp' hs
  change P.powDefined x (p*r) at d1
  change P.powDefined v p at d2
  change P.pow (P.pow x r * v) p = P.pow x (p*r) * P.pow v p at hval
  rw [eq] at hval
  dsimp only [v] at d2 hval
  refine ⟨?_, ?_⟩
  · exact ⟨.inr d1, ⟨.inr shift.1, ⟨hn, hlog⟩, hq⟩, d2⟩
  · change u * P.pow x (p*r) * P.pow _ p = u * P.pow _ p
    rw [hval]
    ring

/-- The wider signed chart admits both centers of the cross-check's example. -/
example (x : ℝ) (hx : x = 1 ∨ x = -1) :
    let env : String → ℝ := fun n => if n = "p" then 1/2 else if n = "r" then 4 else
      if n = "c" then Real.exp 2 else if n = "a" ∨ n = "m" ∨ n = "n" then 2 else 1
    let I := FieldInterpretation.real
    let P := PowerExtension.real
    AllConditionsHold I P env rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.conditions ∧ TermIsDefined I P (Function.update env "x" x) rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit.body := by
  have h₁ : ∃ j : ℤ, (1 : ℝ) = j := ⟨1, by norm_num⟩
  have h₂ : ∃ j : ℤ, (2 : ℝ) = j := ⟨2, by norm_num⟩
  have h₄ : ∃ j : ℤ, (4 : ℝ) = j := ⟨4, by norm_num⟩
  rcases hx with rfl | rfl <;>
    norm_num [rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewritingWithDefinedMonomialSplit, rubi03_05Rule045FunctionTimesPowerOfSumOfXPowerAndXRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
      TermIsDefined, exprValue, evalWithPowers, FieldInterpretation.real, PowerExtension.real,
      intValue?_eq_some_iff, InterpretationLaws.real.pow.pow_neg_one, Real.rpow_one, Real.rpow_two,
      show (4 : ℝ) = (4 : ℤ) by norm_num, Real.rpow_intCast, Real.log_exp, h₁, h₂, h₄, Real.exp_pos]

end OSR.Rubi

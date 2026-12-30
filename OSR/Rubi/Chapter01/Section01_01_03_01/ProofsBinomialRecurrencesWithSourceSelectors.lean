module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter01.Section01_01_03_01.ProofsReductions

@[expose] public section

/-! # The source selectors prevent degree resonance in three binomial recurrences -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem complex_pos_of_lt_zero {z : ℂ} (h : FieldInterpretation.complex.lt 0 z) :
    0 < z.re ∧ z = (z.re : ℂ) :=
  ⟨by simpa using h.2.2, Complex.ext (by simp) (by simpa using h.2.1)⟩

/-- The written reduction and selectors, without a separate nonzero-degree guard. -/
def rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_01Rule003BinomialPowerReduction with
    id := rubi01_01_03_01Rule003BinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:3"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "p") (.int 0),
      .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_01_03_01Rule003BinomialPowerReduction.heads

theorem rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted_holds_real :
    rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.heads, rubi01_01_03_01Rule003BinomialPowerReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted])
  have hn : 0 < env "n" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hN.2.2
  have hp : 0 < env "p" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hP.2.2
  have hd : (env "n") * env "p" + 1 ≠ 0 := (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Rule003BinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Rule003BinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

theorem rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted_holds_complex :
    rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted.heads, rubi01_01_03_01Rule003BinomialPowerReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Rule003BinomialPowerReductionAsPrinted])
  have hn : FieldInterpretation.complex.lt 0 (env "n") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hN.2.2
  have hp : FieldInterpretation.complex.lt 0 (env "p") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hP.2.2
  obtain ⟨hn, he⟩ := complex_pos_of_lt_zero hn
  obtain ⟨hp, he'⟩ := complex_pos_of_lt_zero hp
  have hd : (env "n") * env "p" + 1 ≠ 0 := by
    rw [he, he']
    exact_mod_cast (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Rule003BinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Rule003BinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

/-- The written reduction and selectors, without a separate nonzero-degree guard. -/
def rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_01Rule048TwoBinomialPowersReduction with
    id := rubi01_01_03_01Rule048TwoBinomialPowersReduction.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p.m:48"
    conditions := [.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
      .int (.app2 .mul (.int 2) (.var "n")),
      .gt (.app2 .mul (.int 2) (.var "n")) (.int 0),
      .gt (.var "p") (.int 0),
      .or (.int (.app2 .mul (.int 2) (.var "p"))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .ne (.var "a1") (.int 0),
      .ne (.var "b1") (.int 0),
      .ne (.var "n") (.int 0),
      .ne (.var "a2") (.int 0),
      .ne (.var "b2") (.int 0)] }

noncomputable def rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.heads : List HeadSemantics := rubi01_01_03_01Rule048TwoBinomialPowersReduction.heads

theorem rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted_holds_real :
    rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.heads, rubi01_01_03_01Rule048TwoBinomialPowersReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.app2 .mul (.int 2) (.var "n")) (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hEq := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hn : 0 < 2 * env "n" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hN.2.2
  have hp : 0 < env "p" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hP.2.2
  have hd : (2 * env "n") * env "p" + 1 ≠ 0 := (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Rule048TwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.realWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Rule048TwoBinomialPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hEq
  · exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

theorem rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted_holds_complex :
    rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted.heads, rubi01_01_03_01Rule048TwoBinomialPowersReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.app2 .mul (.int 2) (.var "n")) (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hEq := hc (.eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0)) (by simp [rubi01_01_03_01Rule048TwoBinomialPowersReductionAsPrinted])
  have hn : FieldInterpretation.complex.lt 0 (2 * env "n") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hN.2.2
  have hp : FieldInterpretation.complex.lt 0 (env "p") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hP.2.2
  obtain ⟨hn, he⟩ := complex_pos_of_lt_zero hn
  obtain ⟨hp, he'⟩ := complex_pos_of_lt_zero hp
  have hd : (2 * env "n") * env "p" + 1 ≠ 0 := by
    rw [he, he']
    exact_mod_cast (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Rule048TwoBinomialPowersReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Rule048TwoBinomialPowersReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hEq
  · exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

/-- The written reduction and selectors, without a separate nonzero-degree guard. -/
def rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted : CalculusRule :=
  {rubi01_01_03_01Version4_16Rule007BinomialPowerReduction with
    id := rubi01_01_03_01Version4_16Rule007BinomialPowerReduction.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.1 (a+b x^n)^p:7"
    conditions := [.int (.var "n"),
      .gt (.var "n") (.int 0),
      .gt (.var "p") (.int 0),
      .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.eq (.var "n") (.int 2))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.eq (.var "n") (.int 2))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .or (.or (.or (.int (.app2 .mul (.int 2) (.var "p"))) (.int (.app2 .mul (.int 4) (.var "p")))) (.int (.app2 .mul (.int 3) (.var "p")))) (.gt (.head ⟨"rubi1", "Denominator"⟩ (.args [(.var "p")])) (.head ⟨"rubi1", "Denominator"⟩ (.args [(.app2 .add (.var "p") (.app2 .mul (.int 1) (.pow (.var "n") (.int (-1)))))]))),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0)] }

noncomputable def rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.heads : List HeadSemantics := rubi01_01_03_01Version4_16Rule007BinomialPowerReduction.heads

theorem rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted_holds_real :
    rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.heads, rubi01_01_03_01Version4_16Rule007BinomialPowerReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted])
  have hn : 0 < env "n" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hN.2.2
  have hp : 0 < env "p" := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hP.2.2
  have hd : (env "n") * env "p" + 1 ≠ 0 := (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Version4_16Rule007BinomialPowerReduction_holds_of_laws (InterpretationLaws.realWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Version4_16Rule007BinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

theorem rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted_holds_complex :
    rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted.heads, rubi01_01_03_01Version4_16Rule007BinomialPowerReduction.heads, Heads.denominator], ?_⟩
  intro E _ env hc
  have hN := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted])
  have hP := hc (.gt (.var "p") (.int 0)) (by simp [rubi01_01_03_01Version4_16Rule007BinomialPowerReductionAsPrinted])
  have hn : FieldInterpretation.complex.lt 0 (env "n") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hN.2.2
  have hp : FieldInterpretation.complex.lt 0 (env "p") := by simpa [evalWithPowers, FieldInterpretation.withHeadInterpretation] using hP.2.2
  obtain ⟨hn, he⟩ := complex_pos_of_lt_zero hn
  obtain ⟨hp, he'⟩ := complex_pos_of_lt_zero hp
  have hd : (env "n") * env "p" + 1 ≠ 0 := by
    rw [he, he']
    exact_mod_cast (add_pos (mul_pos hn hp) zero_lt_one).ne'
  apply rubi01_01_03_01Version4_16Rule007BinomialPowerReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) env
  intro c hm
  simp only [rubi01_01_03_01Version4_16Rule007BinomialPowerReduction, List.mem_cons, List.not_mem_nil, or_false] at hm
  subst c
  exact ⟨by simp [DefinedWithPowers], trivial, by simpa [evalWithPowers] using hd⟩

end OSR.Rubi

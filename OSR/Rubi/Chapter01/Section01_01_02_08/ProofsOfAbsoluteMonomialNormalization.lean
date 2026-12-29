module

public import OSR.Rubi.Chapter01.Section01_01_02_08.StatedConstantFactor
public import OSR.Toolkit.AbsoluteMonomialNormalization
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section
noncomputable section

/-!
# Negative scaling in the written monomial normalizations

On a neighborhood of `-1`, `(-x)^m` has a real value while `x^m` does not
when `m` is fractional. The other factors are strictly positive there.
The magnitude-based rewrite then covers all real source points,
without leaving out any signs or orders.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

private theorem negative_near_neg_one : ∀ᶠ v : ℝ in 𝓝 (-1), v < 0 :=
  gt_mem_nhds (by norm_num)

private theorem real_one_integral : ∃ z : ℤ, (1 : ℝ) = z := ⟨1, by norm_num⟩
private theorem real_two_integral : ∃ z : ℤ, (2 : ℝ) = z := ⟨2, by norm_num⟩
private theorem real_neg_one_integral : ∃ z : ℤ, (-1 : ℝ) = z := ⟨-1, by norm_num⟩
private theorem real_neg_two_integral : ∃ z : ℤ, (-2 : ℝ) = z := ⟨-2, by norm_num⟩
private theorem real_four_integral : ∃ z : ℤ, (4 : ℝ) = z := ⟨4, by norm_num⟩
private theorem real_zero_integral : ∃ z : ℤ, (0 : ℝ) = z := ⟨0, by norm_num⟩

private theorem not_integer_between {v : ℝ} (lo : ℤ) (hl : (lo : ℝ) < v)
    (hr : v < ((lo + 1 : ℤ) : ℝ)) : ¬ ∃ z : ℤ, v = z := by
  rintro ⟨z, rfl⟩
  have ha : lo < z := by exact_mod_cast hl
  have hb : z < lo + 1 := by exact_mod_cast hr
  omega

private theorem positive_0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 + v :=
  (show ContinuousAt (fun v : ℝ => 2 + v) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

private theorem positive_1 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.8 (e x)^m (c+d x)^n (a+b x^2)^p:173"
    conditions := [.int (.var "n"),
      .gt (.int 0) (.var "n"),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "d") (.int 0),
      .ne (.var "a") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "p") (.int 0)] }

def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The source is regular at `-1`, including the reciprocal affine factor,
but the written residual takes a fractional power of the negative variable. -/
theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "e" then -1 else if name = "m" then (-1/2) else if name = "n" then -1 else if name = "c" then 2 else 1
  intro h
  have hh := h.2 HeadInterpretation.none (by simp [rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, env, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0, positive_1] with v hv h0 h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, env, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Function.update, hneg, hv.ne, sub_pos, h0, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting, env, PowerExtension.realWithHeads, FieldInterpretation.withHeadInterpretation, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "e") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))) (.var "n"))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [] }

def rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting) (scale := "e")
    (B := (factorsOfProduct rubi01_01_02_08Rule111XPowerTimesLinearPowerTimesQuadraticBinomialPowerRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

end OSR.Rubi

module

public import OSR.Rubi.Chapter01.Section01_01_03_02.StatedRules010To105AndVersion4_16Rules074To075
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

private def integerPartWitness : HeadInterpretation ℝ :=
  { HeadInterpretation.none with fnDefined := fun name _ => name = "k" }

private theorem positive_0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 + v :=
  (show ContinuousAt (fun v : ℝ => 2 + v) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

private theorem positive_1 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 + v :=
  (show ContinuousAt (fun v : ℝ => 2 + v) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

private theorem positive_2 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 2 - v :=
  (show ContinuousAt (fun v : ℝ => 2 - v) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_02Rule102XPowerOverBinomialRewriting with
    id := rubi01_01_03_02Rule102XPowerOverBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:79"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .rat (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0)] }

def rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-1/2) else if name = "a" then 2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted, rubi01_01_03_02Rule102XPowerOverBinomialRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted, rubi01_01_03_02Rule102XPowerOverBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
    refine ⟨⟨(1/2 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    exact not_integer_between 0 (by norm_num) (by norm_num)
      ⟨z, (intValue?_eq_some_iff _ _).1 hz⟩
  · filter_upwards [negative_near_neg_one, positive_1] with v hv h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted, rubi01_01_03_02Rule102XPowerOverBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_02Rule102XPowerOverBinomialRewritingAsPrinted, rubi01_01_03_02Rule102XPowerOverBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_02Rule102XPowerOverBinomialRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_02Rule102XPowerOverBinomialRewriting with
    id := rubi01_01_03_02Rule102XPowerOverBinomialRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.int (-1)))))]
    conditions := [] }

def rubi01_01_03_02Rule102XPowerOverBinomialRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_02Rule102XPowerOverBinomialRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_02Rule102XPowerOverBinomialRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_02Rule102XPowerOverBinomialRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_02Rule102XPowerOverBinomialRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_03_02Rule102XPowerOverBinomialRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting with
    id := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:74"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.var "n") (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-1/2) else if name = "p" then (-1/2) else if name = "a" then 2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_1] with v hv h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting with
    id := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))))]
    conditions := [] }

def rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_03_02Version4_16Rule074XPowerTimesBinomialPowerRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.2 (c x)^m (a+b x^n)^p:75"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.app2 .mul (.var "a2") (.var "b1")) (.app2 .mul (.var "a1") (.var "b2"))) (.int 0),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.app2 .mul (.int 2) (.var "n")) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a1") (.int 0),
    .ne (.var "b1") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "a2") (.int 0),
    .ne (.var "b2") (.int 0)] }

def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-1/2) else if name = "p" then (-1/4) else if name = "a1" then 2 else if name = "a2" then 2 else if name = "b2" then -1 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_1, positive_2] with v hv h1 h2
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h1, h2,
      sub_pos.mp h2, real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a1") (.app2 .mul (.var "b1") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "a2") (.app2 .mul (.var "b2") (.pow (.var "x") (.var "n")))) (.var "p"))))]
    conditions := [] }

def rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_03_02Version4_16Rule075XPowerTimesTwoBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

end OSR.Rubi

module

public import OSR.Rubi.Chapter01.Section01_01_03_06.StatedRules003To036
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

private theorem positive_0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => v ^ 2) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

private theorem positive_1 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

private theorem positive_2 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 1 + (v ^ 2)⁻¹ :=
  (show ContinuousAt (fun v : ℝ => 1 + (v ^ 2)⁻¹) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:3"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .nint (.var "m"),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)] }

def rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "g" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
    simpa only [neg_div] using (fun z hz => (not_integer_between (-1) (by norm_num) (by norm_num)) ⟨z, (intValue?_eq_some_iff _ _).1 hz⟩ : ∀ z : ℤ, FieldInterpretation.real.toInt? (-1/2) ≠ some z)
  · filter_upwards [negative_near_neg_one, positive_0, positive_1] with v hv h0 h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "g") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
    conditions := [] }

def rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting) (scale := "g")
    (B := (factorsOfProduct rubi01_01_03_06Rule003TwoXPowersTimesTwoBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting with
    id := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:23"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .int (.app2 .mul (.var "n") (.pow (.app2 .add (.var "m") (.int 1)) (.int (-1)))),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)] }

def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "g" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0, positive_1] with v hv h0 h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting with
    id := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "g") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
    conditions := [] }

def rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting) (scale := "g")
    (B := (factorsOfProduct rubi01_01_03_06Rule027XPowerTimesThreeBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting with
    id := rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.6 (g x)^m (a+b x^n)^p (c+d x^n)^q (e+f x^n)^r:32"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ne (.var "g") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0),
    .ne (.var "e") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.var "r") (.int 0)] }

def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "g" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else if name = "mn" then -2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0, positive_1, positive_2] with v hv h0 h1 h2
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1, h2,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAsPrinted, rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting with
    id := rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "g") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q"))) (.pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.pow (.var "x") (.var "n")))) (.var "r"))))]
    conditions := [] }

def rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting) (scale := "g")
    (B := (factorsOfProduct rubi01_01_03_06Rule036XPowerTimesThreeBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

end OSR.Rubi

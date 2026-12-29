module

public import OSR.Rubi.Chapter01.Section01_01_03_04.StatedRules002To081AndVersion4_16Rule071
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
def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting with
    id := rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:3"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .nint (.var "m"),
    .ne (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "e" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
    simpa only [neg_div] using (fun z hz => (not_integer_between (-1) (by norm_num) (by norm_num)) ⟨z, (intValue?_eq_some_iff _ _).1 hz⟩ : ∀ z : ℤ, FieldInterpretation.real.toInt? (-1/2) ≠ some z)
  · filter_upwards [negative_near_neg_one, positive_0, positive_1] with v hv h0 h1
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAsPrinted, rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting with
    id := rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "e") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))) (.var "q"))))]
    conditions := [] }

def rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting) (scale := "e")
    (B := (factorsOfProduct rubi01_01_03_04Rule003TwoXPowersTimesBinomialPowerRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q.m:81"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "e" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else if name = "mn" then -2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0, positive_1, positive_2] with v hv h0 h1 h2
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1, h2,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "e") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q"))))]
    conditions := [] }

def rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting) (scale := "e")
    (B := (factorsOfProduct rubi01_01_03_04Rule081XPowerTimesTwoBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted : CalculusRule :=
  {rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.3 General/1.1.3.4 (e x)^m (a+b x^n)^p (c+d x^n)^q:71"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.var "mn") (.app2 .mul (.int (-1)) (.var "n")),
    .ne (.var "e") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "n") (.int 0),
    .ne (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "q") (.int 0)] }

def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads .real := by
  let r := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "e" then -1 else if name = "m" then (-1/2) else if name = "n" then 2 else if name = "mn" then -2 else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting]) ?_ hh
  · real_defined [r, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0, positive_1, positive_2] with v hv h0 h1 h2
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0, h1, h2,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAsPrinted, rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting with
    id := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "e") (.var "I1")
    integrals := [("I1", (.app2 .mul (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.var "p"))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.var "mn")))) (.var "q"))))]
    conditions := [] }

def rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting) (scale := "e")
    (B := (factorsOfProduct rubi01_01_03_04Version4_16Rule071XPowerTimesTwoBinomialPowersRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

end OSR.Rubi

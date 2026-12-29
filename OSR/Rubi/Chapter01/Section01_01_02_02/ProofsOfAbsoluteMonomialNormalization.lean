module

public import OSR.Rubi.Chapter01.Section01_01_02_02.StatedRules008To040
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

private theorem positive_0 : ∀ᶠ v : ℝ in 𝓝 (-1), 0 < 1 + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + v ^ 2) (-1) by fun_prop (disch := norm_num)).eventually (lt_mem_nhds (by norm_num))

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:32"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .eq (.app2 .add (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))) (.var "p")) (.int 0),
    .gt (.var "p") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-3/2) else if name = "p" then (1/4) else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0] with v hv h0
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-3/2) : ℝ) = z :=
      not_integer_between (-2) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-3/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [] }

def rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_02_02Rule031XPowerTimesQuadraticBinomialPowerRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:35"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .int (.app2 .add (.var "p") (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1))))),
    .gt (.var "p") (.int (-1)),
    .gt (.int 0) (.var "p"),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "p") (.int 0)] }

def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-1/2) else if name = "p" then (-1/4) else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
  · filter_upwards [negative_near_neg_one, positive_0] with v hv h0
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting with
    id := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.var "p"))))]
    conditions := [] }

def rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_02_02Rule034XPowerTimesQuadraticBinomialPowerRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

/-- The normalization with the mathematical selectors of the printed rule. -/
def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting with
    id := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.id ++ "AsPrinted"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.2 (c x)^m (a+b x^2)^p:39"
    conditions := [.int (.fn "k" (.args [(.var "m")])),
    .rat (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .nint (.app2 .mul (.app2 .add (.var "m") (.int 1)) (.pow (.int 2) (.int (-1)))),
    .ne (.var "c") (.int 0),
    .ne (.var "m") (.int 0),
    .ne (.var "a") (.int 0),
    .ne (.var "b") (.int 0)] }

def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted.heads : List HeadSemantics := []

/-- The written residual takes a fractional power of a negative real base. -/
theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted.heads .real := by
  let r := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted
  let env : String → ℝ := fun name => if name = "c" then -1 else if name = "m" then (-1/2) else 1
  intro h
  have hh := h.2 integerPartWitness (by simp [rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted.heads, HeadInterpretation.Admits])
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := r) rfl env (-1)
    ?_ ?_ ("I1", r.integrals[0]!.2) (by simp [r, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting]) ?_ hh
  · real_defined [r, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, intValue?_eq_some_iff, DefinedArgumentsWithPowers, Expr.args,
      real_zero_integral, real_one_integral, real_four_integral]
    refine ⟨⟨(1/4 : ℚ), by norm_num⟩, ?_⟩
    intro z hz
    exact not_integer_between 0 (by norm_num) (by norm_num)
      ⟨z, (intValue?_eq_some_iff _ _).1 hz⟩
  · filter_upwards [negative_near_neg_one, positive_0] with v hv h0
    have hneg : 0 < -v := neg_pos.mpr hv
    real_defined [r, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hneg, hv.ne, sub_pos, h0,
      real_one_integral, real_two_integral, real_neg_one_integral, real_neg_two_integral]
  · have hn : ¬ ∃ z : ℤ, ((-1/2) : ℝ) = z :=
      not_integer_between (-1) (by norm_num) (by norm_num)
    have hn' : ∀ z : ℤ, ((-1/2) : ℝ) ≠ z := fun z hz => hn ⟨z, hz⟩
    real_defined [r, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAsPrinted, rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting, env, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, integerPartWitness, HeadInterpretation.none, Function.update, hn, hn', real_one_integral,
      real_two_integral, real_neg_one_integral, real_neg_two_integral]
    simpa only [neg_div] using hn'

/-- The magnitude of the variable can be powered on the entire real source domain.
The numerator of the ratio retains the original scaled power, including its sign
at negative bases and integral orders. The other factors remain unchanged. -/
def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAbsoluteMonomialRatio : CalculusRule :=
  {rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting with
    id := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.id ++ "AbsoluteMonomialRatio"
    result := .app2 .mul (absoluteMonomialCoefficient "c") (.var "I1")
    integrals := [("I1", (.app2 .mul absoluteMonomialFactor (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int 2)))) (.int (-1)))))]
    conditions := [] }

def rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAbsoluteMonomialRatio.heads : List HeadSemantics := []

theorem rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAbsoluteMonomialRatio_holds_real :
    rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAbsoluteMonomialRatio.HoldsForAllExponentsWithHeads rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewritingAbsoluteMonomialRatio.heads .real :=
  absolute_monomial_rewrite_holds (r := rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting) (scale := "c")
    (B := (factorsOfProduct rubi01_01_02_02Rule038XPowerOverQuadraticBinomialRewriting.body).tail)
    (by decide) (by decide) (by decide) (by decide)

end OSR.Rubi

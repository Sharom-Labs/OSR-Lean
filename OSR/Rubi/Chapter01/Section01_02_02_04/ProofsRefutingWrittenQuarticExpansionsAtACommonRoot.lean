module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedRules073To084OfXPowerTimesQuarticPowerOverQuadraticBinomial
public import OSR.Rubi.Chapter01.Section01_02_02_04.StatedVersion4_16Rules044To066OfXPowerWithQuadraticBinomialAndQuartic
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.TrinomialDerivatives
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Written quartic rational expansions at a common root

A zero coefficient divisor can occur when the quadratic denominator and the
quartic numerator share a root. The integration point need not be that root.
The witnesses here use `x=2`, where both source powers are regular.
-/

namespace OSR.Rubi.WrittenQuarticExpansionsAtACommonRoot

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

inductive Case where | trinomial | binomial | olderFour | olderTwo

abbrev r83 := rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion
abbrev r84 := rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
abbrev old60 := rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion
abbrev old62 := rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion

def asPrinted (k : Case) : CalculusRule :=
  let r := match k with
    | .trinomial => r83 | .binomial => r84 | .olderFour => old60 | .olderTwo => old62
  {r with id := r.id ++ "AsPrinted", conditions := r.conditions.take (match k with | .trinomial => 3 | _ => 2)}

private def sample {K : Type*} [Field K] (tri : Bool) (k : String) : K :=
  if k = "a" then -1 else if k = "b" then 2 else if k = "c" ∧ tri = true then 3
  else if k = "m" then 6 else if k = "p" then -2 else 1

local macro "read_quartic_real" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  real_defined [$ts,*, asPrinted, r83, r84, old60, old62,
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    List.take, sample, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Real.rpow_natCast, Real.rpow_intCast,
    intValue?_eq_some_iff, Expr.closed, assignmentWithIntegralValues])

local macro "read_quartic_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  norm_num [$ts,*, asPrinted, r83, r84, old60, old62,
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    List.take, sample, Function.update, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_intCast,
    Complex.cpow_neg_one, Complex.cpow_ne_zero_iff, Complex.mem_slitPlane_iff, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, Expr.variesWith, Expr.varList,
    PrincipalDomain.complex, evalWithPowers, intValue?_eq_some_iff, Expr.closed, assignmentWithIntegralValues, List.lookup])

private theorem lookup_asPrinted (k : Case) (i : String × Expr) (hi : i ∈ (asPrinted k).integrals) :
    (asPrinted k).integrals.lookup i.1 = some i.2 := by
  cases k <;> simp [asPrinted, r83, r84, old60, old62,
    rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion,
    rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansion] at hi
  all_goals rcases hi with rfl | rfl <;> rfl

private theorem near_two : ∀ᶠ z : ℂ in 𝓝 2, z ∈ Complex.slitPlane ∧ 1+z^2 ∈ Complex.slitPlane ∧
    -1+z^4 ∈ Complex.slitPlane ∧ -1+2*z^2+3*z^4 ∈ Complex.slitPlane := by
  have hx : ∀ᶠ z : ℂ in 𝓝 2, z ∈ Complex.slitPlane :=
    Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff])
  have h (f : ℂ → ℂ) (hC : ContinuousAt f 2) (h2 : f 2 ∈ Complex.slitPlane) :
      ∀ᶠ z in 𝓝 2, f z ∈ Complex.slitPlane := hC.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h2)
  exact hx.and ((h _ (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
    ((h _ (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff])).and
      (h _ (by fun_prop) (by norm_num [Complex.mem_slitPlane_iff]))))

/-- The written conditions allow a vanishing resultant and a regular real source. -/
theorem as_printed_not_holds_real (k : Case) : ¬ (asPrinted k).HoldsForAllExponentsWithHeads [] .real := by
  cases k <;> intro h
  all_goals
    have hOn := h.2 (HeadInterpretation.none : HeadInterpretation ℝ) (by simp [HeadInterpretation.Admits])
    first
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .trinomial) rfl (lookup_asPrinted _)
        (sample true) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .binomial) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .olderFour) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .olderTwo) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
  all_goals first
  | (read_quartic_real [HeadInterpretation.none]; done)
  | (filter_upwards [Ioi_mem_nhds (by norm_num : (1 : ℝ) < 2)] with x hx
     change 1 < x at hx
     have hx0 : 0 < x := by linarith
     have hx2 : 1 < x^2 := by nlinarith [mul_pos (sub_pos.mpr hx) (by linarith : 0 < x+1)]
     have hx4 : 1 < x^4 := by nlinarith [mul_pos (sub_pos.mpr hx2) (by linarith : 0 < x^2+1)]
     have hq : 0 < -1+x^4 := by linarith
     have hqt : 0 < -1+2*x^2+3*x^4 := by linarith
     have hb : 0 < 1+x^2 := by positivity
     read_quartic_real [hx0, hq, hqt, hb]; done)
  | (intro Φ; read_quartic_real [HeadInterpretation.none]; done)

set_option maxHeartbeats 800000 in
/-- The same obstruction lies off the principal complex cuts. -/
theorem as_printed_not_holds_complex (k : Case) : ¬ (asPrinted k).HoldsForAllExponentsWithHeads [] .complex := by
  cases k <;> intro h
  all_goals
    have hOn := (h.2 (HeadInterpretation.none : HeadInterpretation ℂ) (by simp [HeadInterpretation.Admits])).2.2
    first
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .trinomial) rfl (lookup_asPrinted _)
        (sample true) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .binomial) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .olderFour) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
    | refine not_holdsOnDomain_of_reduction_result_undefined (r := asPrinted .olderTwo) rfl (lookup_asPrinted _)
        (sample false) 2 ?_ ?_ ?_ hOn
  all_goals first
  | (read_quartic_complex [HeadInterpretation.none]; done)
  | (filter_upwards [near_two] with x hx
     obtain ⟨hx, hb, hq, hqt⟩ := hx
     have hx0 := Complex.slitPlane_ne_zero hx
     have hbx := Complex.slitPlane_ne_zero hb
     have hqx := Complex.slitPlane_ne_zero hq
     have hqtx := Complex.slitPlane_ne_zero hqt
     have h1 : ∃ j : ℤ, (-1 : ℂ) = j := ⟨-1, by norm_num⟩
     have h2 : ∃ j : ℤ, (2 : ℂ) = j := ⟨2, by norm_num⟩
     have h4 : ∃ j : ℤ, (4 : ℂ) = j := ⟨4, by norm_num⟩
     have h6 : ∃ j : ℤ, (6 : ℂ) = j := ⟨6, by norm_num⟩
     have hm2 : ∃ j : ℤ, (-2 : ℂ) = j := ⟨-2, by norm_num⟩
     read_quartic_complex [hx, hx0, hb, hbx, hq, hqx, hqt, hqtx, h1, h2, h4, h6, hm2]; done)
  | (intro Φ; read_quartic_complex [HeadInterpretation.none]; done)

end OSR.Rubi.WrittenQuarticExpansionsAtACommonRoot

namespace OSR.Rubi

open OSR OSR.Calculus WrittenQuarticExpansionsAtACommonRoot

/-- Preserve only the written selectors for the displayed expansion. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {asPrinted .trinomial with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:83" }

/-- The displayed expansion uses no registered heads. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads : List HeadSemantics := []

/-- With `a = -1`, `b = 2`, `c = 3`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .real := as_printed_not_holds_real .trinomial

/-- With `a = -1`, `b = 2`, `c = 3`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .complex := as_printed_not_holds_complex .trinomial

/-- Preserve only the written selectors for the displayed expansion. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {asPrinted .binomial with
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:84" }

/-- The displayed expansion uses no registered heads. -/
def rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads : List HeadSemantics := []

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .real := as_printed_not_holds_real .binomial

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Rule084XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .complex := as_printed_not_holds_complex .binomial

/-- Preserve only the written selectors for the displayed expansion. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {asPrinted .olderFour with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:60" }

/-- The displayed expansion uses no registered heads. -/
def rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads : List HeadSemantics := []

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .real := as_printed_not_holds_real .olderFour

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Version4_16Rule060XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .complex := as_printed_not_holds_complex .olderFour

/-- Preserve only the written selectors for the displayed expansion. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted : CalculusRule :=
  {asPrinted .olderTwo with
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p:62" }

/-- The displayed expansion uses no registered heads. -/
def rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads : List HeadSemantics := []

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_real :
    ¬ rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .real := as_printed_not_holds_real .olderTwo

/-- With `a = -1`, `c = 1`, `m=6`, `p=-2`, and the other coefficients one,
`x=2` has a regular source but the common-root divisor vanishes. -/
theorem rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted_not_holds_complex :
    ¬ rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.HoldsForAllExponentsWithHeads
      rubi01_02_02_04Version4_16Rule062XPowerTimesQuarticBinomialPowerOverQuadraticBinomialExpansionAsPrinted.heads .complex := as_printed_not_holds_complex .olderTwo

end OSR.Rubi
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- Retain the release expansion with the single nonzero scalar divisor. -/
def rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor : CalculusRule :=
  { OSR.Rubi.rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion with
    id := "integration.rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.2 Quartic/1.2.2.4 (f x)^m (d+e x^2)^q (a+b x^2+c x^4)^p.m:83"
    conditions := [.ne (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0)] }

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

private theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.conditions
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.body
      rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.result rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansion] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m"
    = m, env "p" = p at *
  simp only [K.pow_two, Toolkit.pow_four K, K.pow_neg_one] at *
  have hr := hcs
  obtain ⟨⟨hX, hQ⟩, hE⟩ := hF
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hQ0 := K.ne_zero _ _ hQ.self_of_nhds
  have hf := left_ne_zero_of_mul hX0; have ht := right_ne_zero_of_mul hX0
  have hEn := K.ne_zero_of_ne_zero_or_powDefined_neg_one hE.self_of_nhds
  have hXk := hX.mono fun x hx => K.defined_add_int (-2) hx
  have hQk := hQ.mono fun x hx => K.defined_add_int (1) hx
  push_cast at hXk hQk
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by simp_all, ?_⟩⟩
  convert (h1.const_mul (f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹)).add
    (h2.const_mul (-(d * e * f ^ 2 * (c * d ^ 2 + -(b * d * e) + a * e ^ 2)⁻¹))) using 1
  · funext v; simp only [Pi.add_apply]; ring
  rw [K.pow_eq_pow_mul_zpow (-2) hX0 (show m + -2 = m + ((-2 : ℤ) : 𝕜) by push_cast; ring),
    K.pow_eq_pow_mul_zpow (1) hQ0 (show p + 1 = p + ((1 : ℤ) : 𝕜) by push_cast; ring)]
  generalize P.pow (f * t) m = U, P.pow (a + b * t ^ 2 + c * t ^ 4) p = W
  simp only [zpow_neg, zpow_ofNat, pow_one]
  generalize hq : a + b * t ^ 2 + c * t ^ 4 = q at hQ0 ⊢
  generalize hs : c * d ^ 2 + -(b * d * e) + a * e ^ 2 = s at hr ⊢
  field_simp
  rw [← hq, ← hs]
  ring

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_real : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_complex : rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_02_04Rule083XPowerTimesQuarticTrinomialPowerOverQuadraticBinomialExpansionWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


end

end OSR.Rubi

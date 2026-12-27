module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_01.StatedRules001To076
public import OSR.Toolkit.WeightedRecurrence
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LogarithmProducts
import OSR.Toolkit.Sine
import OSR.Toolkit.Tangent
import OSR.Toolkit.Trigonometric
import OSR.Toolkit.TrigonometricValues

@[expose] public section
noncomputable section

/-! # Rubi section 1.4.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
attribute [local simp] _root_.OSR.Toolkit.complex_sin_three_halves_ne_zero _root_.OSR.Toolkit.complex_sin_three_ne_zero _root_.OSR.Toolkit.complex_sin_two_ne_zero _root_.OSR.Toolkit.complex_sin_half_ne_zero _root_.OSR.Toolkit.complex_sin_one_ne_zero _root_.OSR.Toolkit.complex_log_three_ne_zero _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_cos_three_halves_ne_zero _root_.OSR.Toolkit.complex_cos_three_ne_zero _root_.OSR.Toolkit.complex_cos_two_ne_zero _root_.OSR.Toolkit.complex_cos_half_ne_zero _root_.OSR.Toolkit.complex_cos_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology
local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [show CalculusRule.x $r:ident = "x" from rfl, Function.update, $e:ident, Complex.tan_eq_sin_div_cos])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply And.intro
       all_goals first | (apply _root_.OSR.Rubi.Section04_03_09.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | assumption | (filter_upwards with w; simp)))

end

section
open OSR OSR.Calculus OSR.Toolkit
open Lean.Parser.Tactic
local syntax "project" simpArgs (location)? : tactic
macro_rules
  | `(tactic| project [$xs,*] $[$loc:location]?) => `(tactic| simp [$xs,*] $[$loc:location]?)
variable {K : Type} [NontriviallyNormedField K]

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_weightedRecurrenceStep (I : FieldInterpretation K) :
    WeightedRecurrenceStep I rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.conditions rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.body rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.integrals[0].2 (.int 1) := by
  intro env _ z w source
  have im : I.toInt? (-1:K)=some (-1:ℤ) := (I.toInt?_eq _ _).2 (by simp)
  rcases hn : I.toInt? (env "n") with _|jn
  · project [assignmentWithUAndX,rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,hn,im] at source
  rcases hp : I.toInt? (env "p") with _|jp
  · project [assignmentWithUAndX,rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,hp,hn,im] at source
  project [assignmentWithUAndX,rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting,Defined,eval,hn,hp,im] at source ⊢
  have den : env "c"+env "d"*z^jn≠0 := by grind
  have ratio : env "a"+env "b"*(env "c"+env "d"*z^jn)⁻¹ =
      (env "b"+env "a"*env "c"+env "a"*env "d"*z^jn)*(env "c"+env "d"*z^jn)⁻¹ := by
    field_simp [den]
    ring
  rw [←ratio]
  grind

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_real_integer_exponents : rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.Holds .real := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_weightedRecurrenceStep _)

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_complex_integer_exponents : rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.Holds .complex := rewriting_holds_of_weighted_recurrence (rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_weightedRecurrenceStep _)

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_04_01Rule056FunctionTimesPowerOfQuotientOfBinomialByBinomialRewriting _root_.OSR.Rubi.rubi01_04_01Rule052FunctionTimesPowerOfTwoBinomialPowersRewriting _root_.OSR.Rubi.rubi01_04_01Rule053FunctionTimesPowerOfTwoBinomialPowersRewriting
  _root_.OSR.Rubi.rubi01_04_01Rule002FunctionTimesLinearPowerTimesQuadraticPowerRewriting _root_.OSR.Rubi.rubi01_04_01Rule016FunctionTimesPowerOfLinearInFunctionTimesQuadraticInFunctionRewriting _root_.OSR.Rubi.rubi01_04_01Rule034TwoFunctionPowersRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #66: `a + b / (c + d x^n)` over a common denominator, inside a power. -/
theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.conditions rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.body
      rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.result rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.integrals := by
  intro env _ t hF
  simp [rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "u" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨hN, hC⟩, hE⟩ := hF
  have hs (x : 𝕜) (hx : c + d * P.pow x n ≠ 0) :
      (b + a * c + a * d * P.pow x n) * (c + d * P.pow x n)⁻¹ =
        a + b * (c + d * P.pow x n)⁻¹ := by
    field_simp
    ring
  have hC1 := hC.mono fun x h => K.ne_zero_of_ne_zero_or_powDefined_neg_one h
  refine ⟨⟨⟨hN, hC⟩, (hC1.and hE).mono fun x h => (hs x h.1).symm ▸ h.2⟩, fun Φ h1 => ?_⟩
  rwa [hs t hC1.self_of_nhds] at h1

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_real : rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.HoldsForAllExponents .real :=
  rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_off_all_cuts : rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.HoldsOffAllCuts .complex :=
  rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

theorem rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_complex : rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_04_01Rule066FunctionTimesPowerOfBinomialInBinomialRewriting_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) : SubstitutionHoldsForAllExponents I P rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.x rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.conditions rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.body rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.result
      rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.integrals rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution.substs :=
  substitutionHoldsForAllExponents_power K A "n" (by decide) (fun _ hc => env_ne_zero_of_condition_ne_zero (hc _
  (List.mem_of_getElem? (i := 4) rfl)))
    fun env hc hn v hv => .mul_right (.pow_of_power_substitution K A hv (hc _ (List.mem_of_getElem? (i := 0) rfl)) hn)
    (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution))) (.pow
    (.app2 _ (.var rfl) (.app2 _ (.var rfl) .pow_eq_var_of_power_substitution)) (.int _) (by decide))) (.var rfl) (by
    decide))

theorem rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution_holds_real : CalculusRule.HoldsForAllExponents rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution .real :=
  rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution_holds_of_laws PowerDerivativeLaws.real PowerAlgebraLaws.real

theorem rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_01Rule062XPowerTimesPowerOfQuotientOfBinomialByBinomialSubstitution_holds_of_laws PowerDerivativeLaws.complex PowerAlgebraLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting` with `(f x) ^ m` for the list's `(c x) ^ m` in the result, for an integer
`m` or `f > 0`. -/
def rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected : CalculusRule := { rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting with
  id := rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.id ++ "Corrected"
  result := .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m"))
    (.pow (.pow (.var "x") (.var "m")) (.int (-1)))) (.var "I1")
  conditions := .or (.int (.var "m")) (.gt (.var "f") (.int 0)) :: rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting.conditions }

/-- RUBI 1.3.4 #11 of the normalizing rules: `(f x) ^ m/x ^ m` is constant. -/
theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P)
    (hs : ∀ e u p, I.lt 0 e → P.powDefined (e * u) p → P.powDefined u p) :
    ReductionHoldsForAllExponents I P "x" rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.conditions
      rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.body rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.result
      rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.integrals := by
  intro env hcs t hF
  simp [rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected, rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_neg_one] at *
  obtain ⟨hm, -⟩ := hcs
  have hx : ∀ v, P.powDefined (f * v) m → P.powDefined v m := fun v h => by
    rcases hm with hm | hm
    · exact K.defined_of_toInt?_of_ne_zero (right_ne_zero_of_mul (K.ne_zero _ _ h)) hm
    · exact hs _ _ _ hm h
  have hm' : (∃ k : ℤ, m = k) ∨ I.lt 0 f :=
    hm.imp_left (Exists.imp fun k hk => (I.toInt?_eq _ _).1 hk)
  have hr : ∀ v, P.powDefined (f * v) m → P.pow (f * v) m * (P.pow v m)⁻¹ = P.pow f m :=
    fun v h => by
      rw [(A.mul_base f v m hm' h (hx v h)).2, mul_assoc,
        mul_inv_cancel₀ (A.ne_zero _ _ (hx v h)), mul_one]
  obtain ⟨h1, h2, h3⟩ := hF
  refine ⟨⟨h1.mono hx, h2, h3⟩, fun Φ hΦ => ⟨⟨h1, h1.mono hx, h1.mono fun v h =>
    Or.inl (A.ne_zero _ _ (hx v h))⟩, ?_⟩⟩
  refine ((hΦ.const_mul (P.pow f m)).congr_of_eventuallyEq
    (h1.mono fun v h => congrArg (· * Φ "I1" v) (hr v h))).congr_deriv ?_
  rw [← hr t h1.self_of_nhds, mul_assoc, ← mul_assoc _ (P.pow t m),
    inv_mul_cancel₀ (A.ne_zero _ _ (hx t h1.self_of_nhds)), one_mul]

theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected_holds_real : rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.HoldsForAllExponents .real :=
  rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real PowerAlgebraLaws.real
    fun e u p he h => by
      change (0 : ℝ) < e at he
      rcases h with h | ⟨h, k, hk⟩
      · exact Or.inl (pos_of_mul_pos_right h he.le)
      · exact Or.inr ⟨right_ne_zero_of_mul h, k, hk⟩

theorem rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected_holds_complex :
    rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_01Rule063XPowerTimesPowerOfQuotientOfBinomialByBinomialRewritingCorrected_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex PowerAlgebraLaws.complex
    fun e u p he h => by
      obtain ⟨-, hi, he⟩ : (0 : ℂ).im = 0 ∧ e.im = 0 ∧ (0 : ℂ).re < e.re := he
      rcases h with h | ⟨h, k, hk⟩
      · refine Or.inl ?_
        rw [Complex.mem_slitPlane_iff] at h ⊢
        simp only [Complex.mul_re, Complex.mul_im, hi, zero_mul, sub_zero, add_zero] at h
        exact h.imp (fun h => pos_of_mul_pos_right h (le_of_lt he)) right_ne_zero_of_mul
      · exact Or.inr ⟨right_ne_zero_of_mul h, k, hk⟩

end

end OSR.Rubi

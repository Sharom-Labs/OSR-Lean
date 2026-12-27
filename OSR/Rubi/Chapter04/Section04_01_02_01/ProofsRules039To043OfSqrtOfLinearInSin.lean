module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Rubi.Chapter04.Section04_01.Lemmas
import OSR.Toolkit.CarriedIntegrand
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.RealRule
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .root (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) }

theorem rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate_holds_real_integer_exponents : rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.body (rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.integrals[0]!).2 (rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.substs[0]!).2
    (leftFactorOrSelf rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have g0 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[0]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g0
  have g1 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[1]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g1
  have g2 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[2]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g2
  have g3 := hc _ (show rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions[3]! ∈ rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate.conditions by simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy])
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2] at g3
  have pt := hF.self_of_nhds
  rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCorrectedTemplate,rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2] at pt hF ⊢
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  change f≠0 at g3
  let θ := e+f*t
  let P := linearInSineValue a b θ
  let S := Real.sqrt P
  have hab : a^2=b^2 := by change a^2+ -b^2=0 at g1; linarith
  let Q := linearInSineValue c d θ
  let T := Real.sqrt Q
  let coordinate' (x : ℝ) := b * Real.cos (e+f*x) * ((Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹*(Real.sqrt (linearInSineValue a b (e+f*x)))⁻¹)
  let U := coordinate' t
  let B := b*c+a*d
  have sn : S≠0 := pt.1.2
  have tn : T≠0 := pt.2.2
  have hp : 0<P := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) sn.symm)
  have hq : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) tn.symm)
  have sq : S^2=P := Real.sq_sqrt hp.le
  have det : b*c-a*d≠0 := g0
  have cd : c^2-d^2≠0 := g2
  obtain ⟨bn,an,Bn,h1,h2,du⟩ := hasDerivAt_cosine_over_two_sqrts_linear_in_sine (e:=e) (f:=f) (t:=t) hab det cd hp hq
  change B≠0 at Bn
  have eqU (x : ℝ) : bTimesCosineOverSqrtOfLinearInSineValue a b (e+f*x)*(Real.sqrt (linearInSineValue c d (e+f*x)))⁻¹=coordinate' x := by
    dsimp only [bTimesCosineOverSqrtOfLinearInSineValue,coordinate']
    ring
  simp only [eqU] at h1 h2 du
  have derivative : HasDerivAt coordinate' (-(f*S*B/(2*b*T^3))) t := du
  let H (u : ℝ) := b+d*u^2
  have idH : H U*T^2=B := h1
  have hn : H U≠0 := fun h => Bn (by rw [← idH,h,zero_mul])
  have hu := (show Continuous H by dsimp [H]; fun_prop).continuousAt.eventually_ne hn
  refine ⟨g3,⟨⟨hF.1.1,hF.2.1⟩,hF.1.2,hF.2.2⟩,hu,_,derivative,?_⟩
  change P*S⁻¹*T⁻¹ = -(2*b*f⁻¹*(H U)⁻¹*(-(f*S*B/(2*b*T^3))))
  rw [← sq,← idH]
  field_simp [g3,bn,sn,tn,hn]

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open OSR.Toolkit
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- Restrict the source radical to its nonzero chart. All other fields are inherited. -/
def rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCorrectedTemplate : CalculusRule :=
  { rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy with body :=
      (.app2 .mul (.app2 .mul (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.pow (.app2 .root (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int 2)) (.int (-1)))) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1)))) }

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

/-- `rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate : CalculusRule := rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy

/-- counterexample: The argument of the source square root can vanish at an admissible input where the substitution divides by its square root. Use P/√P in the source to select the punctured domain. -/
theorem rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole true)) (t:=0) rfl (i:=rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_02_01Rule040SqrtOfLinearInSinOverLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

/-- `rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate`, stated through its shared definition. -/
def rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate : CalculusRule := rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy

/-- counterexample: The source product of roots admits a zero of the radical used in a substitution denominator. Use the punctured source pattern and preserve the replacement. -/
theorem rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate_not_holds_real_integer_exponents : ¬rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerate.Holds .real := by
  show ¬rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.Holds .real
  have i0 : intValue? (0:ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  apply Section04_01.not_holds_of_undefined_substitution (env:=(Section04_01.sampleForSubstitutionPole true)) (t:=0) rfl (i:=rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.integrals[0]!) (g:=rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy.substs[0]!.2)
  · intro k hk
    simp only [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> rnorm [Condition.Holds, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, i0, im, i2]
  · apply Filter.Eventually.of_forall
    intro v
    rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]
    linarith only [Real.sin_le_one (Real.pi/2+v)]
  · simp [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy]
  · rfl
  · rnorm [rubi04_01_02_01Rule042SqrtOfLinearInSinOverSqrtOfLinearInSinSubstitutionNondegenerateCopy, Defined, eval, FieldInterpretation.real, Section04_01.sampleForSubstitutionPole, im, i2, i0]

end

/-! Substitutions with a factor `√(cos² w) / cos w` -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution.heads], fun E _ => real_trig_substitution_holds_away_from_zeros_withHeadInterpretation (a := "e") (b := "f") E .cos (by decide) (by decide) (by decide) (by decide)
    fun env H₀ => by
    have hf₀ : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "f") (H₀ _ (List.mem_of_getElem? (i := 6)
      rfl))
    have ha₀ : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (e := .var "a") (H₀ _ (List.mem_of_getElem? (i := 4)
      rfl))
    have hq : env "a" ^ 2 + -1 * env "b" ^ 2 = 0 := by
      simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, RealRule.real_extension_pow_eq_rpow] using (H₀ _ (List.mem_of_getElem? (i := 1)
        rfl))
    refine ⟨hf₀, fun σ => env "a" * (env "f")⁻¹ * σ, fun v => Real.sin (env "e" + env "f" * v), fun
      v hc hF => ?_⟩
    dsimp only [rubi04_01_02_01Rule043SqrtOfLinearInSinTimesPowerOfLinearInSinSubstitution, TrigSubstitutionPoint] at hF ⊢
    simp (disch := first | decide | rfl) only [RealRule.definedWithPowers_real_var_iff, RealRule.definedWithPowers_real_int_iff, RealRule.definedWithPowers_real_binary_iff,
      RealRule.definedWithPowers_real_inv_iff, RealRule.definedWithPowers_real_sq_iff, RealRule.definedWithPowers_real_nat_pow_iff, RealRule.definedWithPowers_real_quarter_pow_iff, RealRule.definedWithPowers_real_sqrt_iff,
      RealRule.definedWithPowers_real_unary_iff, RealRule.definedWithPowers_real_trig_ratio_iff, RealRule.definedWithPowers_real_pow_iff, evalWithPowers, RealRule.small_int_casts_real,
      RealRule.real_extension_pow_eq_rpow, RealRule.real_interpretation_function_values, RealRule.real_interpretation_trig_ratio_values, Function.update_self,
      Function.update_of_ne, true_and, and_true, one_mul, mul_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at hF ⊢
    have hsc := Real.sin_sq_add_cos_sq (env "e" + env "f" * v)
    have hD := RealRule.hasStrictDerivAt_sin_line (env "e") (env "f") v
    obtain ⟨σ, s₀, s₁, s₂, s₃⟩ := RealRule.exists_sign_eq_abs_div hc
    have hc' := abs_pos.2 hc
    have hf₁ : Real.cos (env "e" + env "f" * v) * env "f" ≠ 0 := mul_ne_zero hc hf₀
    have x₁ : 0 < env "a" + env "b" * Real.sin (env "e" + env "f" * v) := RealRule.add_mul_sin_pos_of_nonneg
      hc hsc ha₀ hq hF.1
    obtain ⟨ha, x₂, x₃⟩ := RealRule.conjugate_pos_of_add_mul_sin_pos hc hsc ha₀ hq x₁
    have t₁ := Real.sqrt_pos.2 x₁
    have t₂ := Real.sqrt_pos.2 x₂
    have t₃ := Real.mul_self_sqrt x₁.le
    have x₄ : |env "a" * Real.cos (env "e" + env "f" * v)| = env "a" * |Real.cos (env "e" + env "f"
      * v)| := by rw [abs_mul, abs_of_pos ha]
    have hac : env "a" * Real.cos (env "e" + env "f" * v) ≠ 0 := mul_ne_zero ha₀ hc
    have t := x₄ ▸ RealRule.sqrt_mul_sqrt_eq_abs x₁ x₃
    rw [s₀]
    refine ⟨fun E hE hx => ?_, by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), _, hD, hf₁, ?_⟩
    · rw [hx, hE "a" (by decide) (by decide), hE "b" (by decide) (by decide), hE "e" (by decide) (by
      decide), hE "f" (by decide) (by decide)]
      refine ⟨by
        (try casesm* _ ∧ _)
        constructorm* _ ∧ _ <;>
          first | assumption | exact .inl (by assumption) | exact le_of_lt (by assumption) |
            positivity |
            (change _ ≠ _; positivity), ?_⟩
      rw [mul_assoc (env "f"), t]
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      field_simp
    · skip
      generalize (env "c" + env "d" * Real.sin (env "e" + env "f" * v)) ^ env "n" = T at *
      generalize √(env "a" + env "b" * Real.sin (env "e" + env "f" * v)) = X at *
      generalize √(env "a" + -1 * env "b" * Real.sin (env "e" + env "f" * v)) = Y at *
      generalize |Real.cos (env "e" + env "f" * v)| = A at *
      rw [s₁]
      have t₅ := t₁.ne'
      have t₆ := t₂.ne'
      field_simp
      linear_combination T * t - (T * env "a" * A) * s₂⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (O : NatCombinationOfPositiveDifferencesNonzeroLaw I) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.conditions
      (.app2 .add (.app2 .mul (.int 0) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b")
          (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int
          (-1)))) rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.body)
      rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.result rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.integrals := by
  refine L.reduction_holds (derivative% rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction) rfl (by decide) fun env hc x hF => ?_
  simp only [rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
        Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one,
        Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "e" = e, env "f" = f, env "c" = c, env "d" = d,
      env "n" = n at *
  obtain ⟨H1, hq1, H2, Ho1, H3, ⟨k1, hi1⟩, H4, H5, H6, H7⟩ := hc
  obtain rfl : n = (k1 : 𝕜) / 2 := by linear_combination (1 / 2) * hi1
  obtain ⟨H8, H9, H10⟩ := hF
  have hp1 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin (e + f * x))) 1 1 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  have hp2 := L.shift (v := c + d * I.sin (e + f * x)) (e := (k1 : 𝕜) / 2 + 1 + -1) (r := P.pow
      (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2)) 1 0 H10 rfl
      (by push_cast; ring) (by
          simp only [zpow_neg_one, zpow_one, zpow_zero, zpow_neg, zpow_ofNat, pow_zero, pow_one,
            mul_one, one_mul])
  simp only [hp1.2, hp2.2, and_true]
  have hn1 : (k1 : 𝕜) + 2 ≠ 0 := fun h => O.combination _ _ _ _ 1 1 0 (by decide) Ho1 Ho1
      (by push_cast; linear_combination -h)
  have hn2 : c - d ≠ 0 := fun h => H2 (by linear_combination (c + d) * h)
  have hn3 : c + d ≠ 0 := fun h => H2 (by linear_combination (c - d) * h)
  have hn4 : f * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin
      (e + f * x)) 2 ≠ 0 := by
    rw [show f * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) * I.root (a + b * I.sin (e + f * x)) 2 =
        (1 / 2) * ((k1 : 𝕜) + 2) * f * I.root (a + b * I.sin (e + f * x)) 2 * (c - d) * (c + d) by
        (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hn1))
        (H6)) ((L.root_ne_zero H9 H8))) (hn2)) (hn3)
  have hn5 : 2 * b * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) ≠ 0 := by
    rw [show 2 * b * ((k1 : 𝕜) / 2 + 1) * (c ^ 2 + -1 * d ^ 2) = ((k1 : 𝕜) + 2) * b * (c - d) *
        (c + d) by (field_simp <;> ring)]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (hn1) (H5)) (hn2)) (hn3)
  refine ⟨⟨H9, hp1.1⟩, ⟨⟨⟨hp1.1, H9, hn4⟩, hn5⟩, fun _ => H8⟩, ?_⟩
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * d - b * c) *
      (a * d * (k1 : 𝕜) + 2 * a * d - b * c + b * d * I.sin (e + f * x) * (k1 : 𝕜) + b * d * I.sin
      (e + f * x)))) / (I.root (a + b * I.sin (e + f * x)) 2 * ((k1 : 𝕜) + 2) * (c - d) * (c + d) *
      (a + b * I.sin (e + f * x)))) (L.fn.cos_sq_eq (e + f * x)) ?_
  have hs1 := L.root_sq _ H9
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (a * c * d *
      (k1 : 𝕜) + 3 * a * c * d + a * d ^ 2 * I.sin (e + f * x) * (k1 : 𝕜) + 3 * a * d ^ 2 * I.sin
      (e + f * x) - b * c ^ 2 - b * c * d * I.sin (e + f * x) * (k1 : 𝕜) - 3 * b * c * d * I.sin
      (e + f * x) - b * d ^ 2 * (k1 : 𝕜) - 2 * b * d ^ 2))) / (b * I.root (a + b * I.sin
      (e + f * x)) 2 * ((k1 : 𝕜) + 2) * (c - d) * (c + d))) hs1 ?_
  refine eq_of_eq_add_mul_sub ((-(P.pow (c + d * I.sin (e + f * x)) ((k1 : 𝕜) / 2) * (c + d * I.sin
      (e + f * x)) * (a * d * (k1 : 𝕜) + 3 * a * d - b * c + b * d * I.sin (e + f * x) *
      (k1 : 𝕜) + 2 * b * d * I.sin (e + f * x)))) / (b * I.root (a + b * I.sin (e + f * x)) 2 *
      ((k1 : 𝕜) + 2) * (c - d) * (c + d) * (a + b * I.sin (e + f * x)))) hq1 ?_
  have hx1 : I.root (a + b * I.sin (e + f * x)) 2 ≠ 0 := (L.root_ne_zero H9 H8)
  have hn6 : (k1 : 𝕜) / 2 + 1 ≠ 0 := by
    rw [show (k1 : 𝕜) / 2 + 1 = (1 / 2) * ((k1 : 𝕜) + 2) by (field_simp <;> ring)]
    exact mul_ne_zero (by norm_num) (hn1)
  rw [show (k1 : 𝕜) + 2 = 2 * ((k1 : 𝕜) / 2 + 1) by ring]
  have hn7 : c - d ≠ 0 := fun h => hn2 (by linear_combination h)
  have hn8 : c + d ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize I.sin (e + f * x) = X1 at *
  generalize P.pow (c + d * X1) ((k1 : 𝕜) / 2) = X2 at *
  generalize I.root (a + b * X1) 2 = X3 at *
  generalize I.cos (e + f * x) = X4 at *
  generalize eD1 : (k1 : 𝕜) / 2 + 1 = D1 at *
  generalize eD2 : c ^ 2 + -1 * d ^ 2 = D2 at *
  generalize eD3 : a + b * X1 = D3 at *
  generalize eD4 : c - d = D4 at *
  generalize eD5 : c + d = D5 at *
  field_simp
  subst eD1 eD2 eD3 eD4 eD5
  field_simp
  ring

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .real :=
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin (TrigAndExpLaws.realWithHeads E)
        (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.realWithHeads E) (.realWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

theorem rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction .complex := .of_off_all_cuts (by decide) <|
  ⟨by
      simp [AllHeadsHaveMeaning, rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction.heads], fun E _ => ⟨excludedPointsAreIsolatedForAllExponents_const_add_mul_sin
        (TrigAndExpLaws.complexWithHeads E) (by decide) (by decide) (by decide)
    (by decide) fun _ hc => ⟨env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 7) rfl)),
      env_ne_zero_of_condition_ne_zero (hc _ (List.mem_of_getElem? (i := 8) rfl))⟩,
    ((rubi04_01_02_01Rule039SqrtOfLinearInSinTimesPowerOfLinearInSinReduction_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complexWithHeads E)).holds_away_from_excluded_expression _)⟩⟩

end

end OSR.Rubi

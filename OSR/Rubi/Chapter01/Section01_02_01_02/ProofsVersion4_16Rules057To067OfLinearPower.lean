module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules027To058WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedVersion4_16Rules059To083WithPowersOfLinear
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.NormNum.RealSqrt
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.QuadraticToolkit
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.ConstantFactorSubstitution
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.QuadraticRadicands
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.ScaledRootRatio
import OSR.Toolkit.SquareRootRatio
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SummandsAndFactors
import OSR.Toolkit.TrigonometricValues
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:67"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")))
  result := (.app2 .mul (.app2 .mul (.int 1) (.pow (.var "e") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app2 .mul (.int 4) (.var "c")) (.int (-1))))) (.app2 .mul (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))) (.pow (.pow (.var "e") (.int 2)) (.int (-1))))) (.var "p"))))]
  substs := [("I1", (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))]
  independent := ["a", "b", "c", "d", "e", "m", "p"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .ne (.var "e") (.int 0)]
  priority := 19655
  description := "RUBI 1.2.1.2 #67"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:67" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#67"

end

section

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- `integration.rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate` in the extension, for any domain satisfying `FractionalPower.PowerDerivativeLaws`. -/
theorem rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : FractionalPower.PowerExtension I) (K : FractionalPower.PowerDerivativeLaws I P) :
    FractionalPower.SubstitutionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.body
      rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.result rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.integrals rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.substs := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate, FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.assignmentWithSubstitutedIntegralValuesWithPowers, FractionalPower.substitutedValueAtWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m, env "p" = p at *
  obtain ⟨hdisc, hrel, he⟩ := hcs
  obtain ⟨hD, hA⟩ := hF
  have hc : c ≠ 0 := by
    rintro rfl
    have hb : b = 0 := (mul_eq_zero.1 (show b * e = 0 by linear_combination -hrel)).resolve_right he
    apply hdisc
    rw [K.pow_two, hb]; ring
  have he2 : P.pow e 2 ≠ 0 := by rw [K.pow_two]; exact pow_ne_zero 2 he
  have hg : ∀ v, a + -(P.pow b 2 * P.pow (4 * c) (-1)) + c * P.pow (d + e * v) 2 * P.pow (P.pow e 2) (-1) =
      a + b * v + c * P.pow v 2 := by
    intro v
    simp only [K.pow_two, K.pow_neg_one]
    have h : a + -(b ^ 2 * (4 * c)⁻¹) + c * (d + e * v) ^ 2 * (e ^ 2)⁻¹ - (a + b * v + c * v ^ 2) =
        (2 * c * d + -(b * e)) * (v * e⁻¹ + (2 * c * d + b * e) * (4 * c)⁻¹ * (e ^ 2)⁻¹) := by
      field_simp; ring
    rw [hrel, zero_mul, sub_eq_zero] at h
    exact h
  have hcont : Continuous fun u => a + -(P.pow b 2 * P.pow (4 * c) (-1)) + c * P.pow u 2 * P.pow (P.pow e 2) (-1) := by
    simp only [K.pow_two]; fun_prop
  refine ⟨⟨K.defined_nhds _ _ hD.self_of_nhds, ⟨Or.inl hc, Or.inl he2⟩,
    (hcont.tendsto (d + e * t)).eventually (K.defined_nhds _ _ (by rw [hg t]; exact hA.self_of_nhds))⟩,
    fun Φ h1 => ⟨Or.inl he, ?_⟩⟩
  have hl : HasDerivAt (fun v => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  convert ((h1.comp t hl).const_mul (P.pow e (-1))) using 1
  · rfl
  rw [hg t, K.pow_neg_one]
  field_simp

theorem rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.real FractionalPower.PowerExtension.real FractionalPower.PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_of_laws FieldInterpretation.complex FractionalPower.PowerExtension.complex FractionalPower.PowerDerivativeLaws.complex

end

section

attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

theorem Section01_02_01_02.eventually_ne_zero_of_continuousAt {f : ℂ → ℂ} {t : ℂ} (hc : ContinuousAt f t) (h : f t ≠ 0) :
    ∀ᶠ w in 𝓝 t, f w ≠ 0 := hc.eventually_ne h

end

section

attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])

end

section

attribute [local simp] _root_.OSR.Toolkit.intValue_complex_nine _root_.OSR.Toolkit.intValue_complex_eight _root_.OSR.Toolkit.intValue_complex_seven _root_.OSR.Toolkit.intValue_complex_six _root_.OSR.Toolkit.intValue_complex_five _root_.OSR.Toolkit.intValue_complex_four _root_.OSR.Toolkit.intValue_complex_three _root_.OSR.Toolkit.intValue_complex_two _root_.OSR.Toolkit.intValue_complex_fourteen _root_.OSR.Toolkit.intValue_complex_thirteen _root_.OSR.Toolkit.intValue_complex_twelve _root_.OSR.Toolkit.intValue_complex_eleven _root_.OSR.Toolkit.intValue_complex_ten _root_.OSR.Toolkit.intValue_complex_one _root_.OSR.Toolkit.intValue_complex_zero _root_.OSR.Toolkit.intValue_complex_neg_nine _root_.OSR.Toolkit.intValue_complex_neg_eight _root_.OSR.Toolkit.intValue_complex_neg_seven _root_.OSR.Toolkit.intValue_complex_neg_six _root_.OSR.Toolkit.intValue_complex_neg_five _root_.OSR.Toolkit.intValue_complex_neg_four _root_.OSR.Toolkit.intValue_complex_neg_three _root_.OSR.Toolkit.intValue_complex_neg_two _root_.OSR.Toolkit.intValue_complex_neg_fourteen _root_.OSR.Toolkit.intValue_complex_neg_thirteen _root_.OSR.Toolkit.intValue_complex_neg_twelve _root_.OSR.Toolkit.intValue_complex_neg_eleven _root_.OSR.Toolkit.intValue_complex_neg_ten _root_.OSR.Toolkit.intValue_complex_neg_one _root_.OSR.Toolkit.complex_one_add_sinh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_sin_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cosh_one_ne_zero _root_.OSR.Toolkit.complex_one_add_cos_one_ne_zero
open OSR OSR.Calculus Filter Topology

local macro "cnorm" r:ident e:ident : tactic =>
  `(tactic| norm_num [$r:ident,$e:ident, _root_.OSR.Condition.Holds, _root_.OSR.Defined, _root_.OSR.eval, _root_.OSR.FieldInterpretation.complex,
    assignmentWithSubstitutedIntegralValues, substitutedValueAt, assignmentWithIntegralValues, List.lookup, Complex.cot_eq_cos_div_sin,
    Complex.tan_eq_sin_div_cos] <;> try norm_num [$r:ident,$e:ident])
local macro "source_complex_near" r:ident e:ident : tactic =>
  `(tactic| first
    | (apply Eventually.of_forall; intro w; cnorm $r:ident $e:ident; done)
    | (cnorm $r:ident $e:ident
       repeat' apply Filter.Eventually.and
       all_goals first | (apply _root_.OSR.Rubi.Section01_02_01_02.eventually_ne_zero_of_continuousAt; fun_prop; norm_num) | filter_upwards with w; simp))

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

open Lean.Parser.Tactic

local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.body (rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real, hm, i2,i3,im] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.real, hp, i2,i3,im] at h
  have g0 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[0]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3,hm,hp] at g0
  have g1 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[1]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3,hm,hp] at g1
  have g2 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3,hm,hp] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,i3,hm,hp] at hPoint hF ⊢
  have cc : env "c" ≠ 0 := by
    intro hz
    have hb : env "b" = 0 := by
      simpa [hz,g2] using g1
    simp [hz,hb] at g0
  let U (v : ℝ) := env "d"+env "e"*v
  let P (v : ℝ) := env "a"+env "b"*v+env "c"*v^2
  let H (u : ℝ) := env "a" + -(env "b"^2*((env "c")⁻¹*(1/4))) + env "c"*u^2*((env "e")^2)⁻¹
  have idH (v : ℝ) : H (U v) = P v := by
    dsimp [H,U,P]
    field_simp [cc,g2]
    clear * - g1
    grobner
  have dm : m<0 → U t ≠ 0 := by dsimp [U]; tauto
  have dp : p<0 → P t ≠ 0 := by dsimp [P]; tauto
  have dv := eventually_ne_zero_of_imp (f:=fun z : ℝ => z) continuousAt_id dm
  have dz := eventually_ne_zero_of_imp (f:=H) (t:=U t) (by dsimp [H]; fun_prop)
    (fun k => by rw [idH]; exact dp k)
  have derivative : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  refine ⟨g2, ⟨?_, ⟨cc,g2⟩, ?_⟩, env "e", ?_, ?_⟩
  · intro h; exact dv.mono fun _ hh => hh h
  · intro h; exact dz.mono fun _ hh => hh h
  · simpa using (hasDerivAt_id' t).const_mul (env "e")
  · change U t^m * P t^p = (env "e")⁻¹ * (U t^m * H (U t)^p)*env "e"
    rw [idH]
    field_simp

theorem rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate_holds_complex_integer_exponents : rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.Holds .complex := by
  apply substitution_holds_with_constant_factor rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.body (rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.integrals[0]!).2 (rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℂ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℂ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℂ) = some (3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have h := hF.self_of_nhds
    rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex, hm, i2,i3,im] at h
  rcases hp : intValue? (env "p") with _ | p
  · have h := hF.self_of_nhds
    rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Defined,eval,FieldInterpretation.complex, hp, i2,i3,im] at h
  have g0 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[0]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im,i2,i3,hm,hp] at g0
  have g1 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[1]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im,i2,i3,hm,hp] at g1
  have g2 := hc _ (show rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions[2]! ∈ rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.complex,im,i2,i3,hm,hp] at g2
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_02_01_02Version4_16Rule067LinearPowerTimesQuadraticPowerSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.complex,im,i2,i3,hm,hp] at hPoint hF ⊢
  have cc : env "c" ≠ 0 := by
    intro hz
    have hb : env "b" = 0 := by
      simpa [hz,g2] using g1
    simp [hz,hb] at g0
  let U (v : ℂ) := env "d"+env "e"*v
  let P (v : ℂ) := env "a"+env "b"*v+env "c"*v^2
  let H (u : ℂ) := env "a" + -(env "b"^2*((env "c")⁻¹*(1/4))) + env "c"*u^2*((env "e")^2)⁻¹
  have idH (v : ℂ) : H (U v) = P v := by
    dsimp [H,U,P]
    field_simp [cc,g2]
    clear * - g1
    grobner
  have dm : m<0 → U t ≠ 0 := by dsimp [U]; tauto
  have dp : p<0 → P t ≠ 0 := by dsimp [P]; tauto
  have dv := eventually_ne_zero_of_imp (f:=fun z : ℂ => z) continuousAt_id dm
  have dz := eventually_ne_zero_of_imp (f:=H) (t:=U t) (by dsimp [H]; fun_prop)
    (fun k => by rw [idH]; exact dp k)
  have derivative : HasDerivAt U (env "e") t := by
    simpa [U] using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  refine ⟨g2, ⟨?_, ⟨cc,g2⟩, ?_⟩, env "e", ?_, ?_⟩
  · intro h; exact dv.mono fun _ hh => hh h
  · intro h; exact dz.mono fun _ hh => hh h
  · simpa using (hasDerivAt_id' t).const_mul (env "e")
  · change U t^m * P t^p = (env "e")⁻¹ * (U t^m * H (U t)^p)*env "e"
    rw [idH]
    field_simp

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:62"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.int 1) (.pow (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2))) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "e") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.int 2))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.int 1) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 4))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 19078
  description := "RUBI 1.2.1.2 #62"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:62" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#62"

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

open Lean.Parser.Tactic

local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.body (rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.integrals[0]!).2 (rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions[0]! ∈ rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions[1]! ∈ rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions[2]! ∈ rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g2
  have g3 := hc _ (show rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions[3]! ∈ rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g3
  have i4 : intValue? (4:ℝ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,i3,i4] at hPoint hF ⊢
  let D := env "b"^2 + -(4*env "a"*env "c")
  let L := -(env "c"*D⁻¹)
  let A := env "d"+env "e"*t
  let Q := env "a"+env "b"*t+env "c"*t^2
  let J (u : ℝ) := 1 + -(env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹))
  have lp : 0 < L := neg_pos.mpr g2.2
  have dd := g3.1
  have cc : env "c" ≠ 0 := by intro h; simp [L,h] at lp
  have ee : env "e" ≠ 0 := by intro h; simp [h,cc,dd] at g1
  have affine : ∀ᶠ x in 𝓝 t, 0 ≤ env "d"+env "e"*x := hF.1.1
  have ap : 0<A := linear_pos_of_eventually_nonneg _ _ _ ee affine
  have qs : Real.sqrt Q ≠ 0 := hPoint.2.2
  have qp : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm qs))
  have ss : Real.sqrt A ^ 2 = A := Real.sq_sqrt ap.le
  have ss4 : Real.sqrt A ^ 4 = A^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,ss]
  have idJ : J (Real.sqrt A) = 4*L*Q := by
    dsimp [J,L,Q]
    rw [ss4]
    field_simp [dd,show D ≠ 0 from g0]
    dsimp [D,A]
    clear * - g1
    grobner
  have jp : 0 < J (Real.sqrt A) := by rw [idJ]; positivity
  have jnear : ∀ᶠ u in 𝓝 (Real.sqrt A), 0 < J u :=
    (show Continuous J by dsimp [J]; fun_prop).continuousAt.eventually (lt_mem_nhds jp)
  have js : Real.sqrt (J (Real.sqrt A)) = 2*Real.sqrt L*Real.sqrt Q := by
    rw [idJ,Real.sqrt_mul (mul_nonneg (by norm_num) lp.le), Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have dv : HasDerivAt (fun x : ℝ => env "d"+env "e"*x) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have der := dv.sqrt ap.ne'
  have C : ∀ᶠ u in 𝓝 (Real.sqrt A), env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹) ≤ 1 :=
    jnear.mono fun _ hj => by dsimp [J] at hj; linarith
  have C' := jnear.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'
  refine ⟨⟨ee,g0,g2.2.le⟩, affine, ⟨⟨⟨dd,g0⟩, C⟩,C'⟩, _, der, ?_⟩
  change ((Real.sqrt Q)⁻¹*(Real.sqrt A)⁻¹) =
    4*(env "e")⁻¹*(Real.sqrt L)*(Real.sqrt (J (Real.sqrt A)))⁻¹ * (env "e"/(2*Real.sqrt A))
  rw [js]
  field_simp [ee,qs,(Real.sqrt_pos.mpr ap).ne',(Real.sqrt_pos.mpr lp).ne']
  norm_num

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution with non-degeneracy conditions (numerically checked) -/
def rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:63"
  shape := .antiderivSubst; x := "x"
  body := (.app2 .mul (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)) (.pow (.app2 .root (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "e") (.int (-1)))) (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))) (.int 2))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "x") (.int 2)) (.pow (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.var "x") (.int 4))) (.pow (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int (-1))))) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.int 2)))]
  independent := ["a", "b", "c", "d", "e"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0),
    .gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1)))),
    .ne (.var "e") (.int 0),
    .ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)]
  priority := 19014
  description := "RUBI 1.2.1.2 #63"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p:63" "1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m#63"

end

section

open OSR OSR.Calculus OSR.Toolkit Filter Topology

open Lean.Parser.Tactic

local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.Holds .real := by
  apply substitution_holds_with_constant_factor rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.body (rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.integrals[0]!).2 (rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.substs[0]!).2
    (leftFactorOrSelf rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.result) (by decide) (by decide)
  intro env hc t hF
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i2 : intValue? (2:ℝ) = some (2) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have i3 : intValue? (3:ℝ) = some (3) := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have g0 := hc _ (show rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions[0]! ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g0
  have g1 := hc _ (show rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions[1]! ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g1
  have g2 := hc _ (show rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions[2]! ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g2
  have g3 := hc _ (show rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions[3]! ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g3
  have g4 := hc _ (show rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions[4]! ∈ rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate.conditions by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate])
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,Condition.Holds,Defined,eval,FieldInterpretation.real,im,i2,i3] at g4
  have i4 : intValue? (4:ℝ) = some 4 := (intValue?_eq_some_iff _ _).mpr (by norm_num)
  have hPoint := hF.self_of_nhds
  rnorm [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate,leftFactorOrSelf,Defined,eval,FieldInterpretation.real,im,i2,i3,i4] at hPoint hF ⊢
  let D := env "b"^2 + -(4*env "a"*env "c")
  let L := -(env "c"*D⁻¹)
  let A := env "d"+env "e"*t
  let Q := env "a"+env "b"*t+env "c"*t^2
  let J (u : ℝ) := 1 + -(env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹))
  have lp : 0 < L := neg_pos.mpr g2.2
  have dd := g4.1
  have cc : env "c" ≠ 0 := by intro h; simp [L,h] at lp
  have ee : env "e" ≠ 0 := by intro h; simp [h,cc,dd] at g1
  have affine : ∀ᶠ x in 𝓝 t, 0 ≤ env "d"+env "e"*x := hF.1
  have ap : 0<A := linear_pos_of_eventually_nonneg _ _ _ ee affine
  have qs : Real.sqrt Q ≠ 0 := hPoint.2.2
  have qp : 0<Q := Real.sqrt_pos.mp (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm qs))
  have ss : Real.sqrt A ^ 2 = A := Real.sq_sqrt ap.le
  have ss4 : Real.sqrt A ^ 4 = A^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,ss]
  have idJ : J (Real.sqrt A) = 4*L*Q := by
    dsimp [J,L,Q]
    rw [ss4]
    field_simp [dd,show D ≠ 0 from g0]
    dsimp [D,A]
    clear * - g1
    grobner
  have jp : 0 < J (Real.sqrt A) := by rw [idJ]; positivity
  have jnear : ∀ᶠ u in 𝓝 (Real.sqrt A), 0 < J u :=
    (show Continuous J by dsimp [J]; fun_prop).continuousAt.eventually (lt_mem_nhds jp)
  have js : Real.sqrt (J (Real.sqrt A)) = 2*Real.sqrt L*Real.sqrt Q := by
    rw [idJ,Real.sqrt_mul (mul_nonneg (by norm_num) lp.le), Real.sqrt_mul (by norm_num : (0:ℝ)≤4)]
    norm_num
  have dv : HasDerivAt (fun x : ℝ => env "d"+env "e"*x) (env "e") t := by
    simpa using ((hasDerivAt_id' t).const_mul (env "e")).const_add (env "d")
  have der := dv.sqrt ap.ne'
  have C : ∀ᶠ u in 𝓝 (Real.sqrt A), env "b"^2*u^4*(D⁻¹*(env "d"^2)⁻¹) ≤ 1 :=
    jnear.mono fun _ hj => by dsimp [J] at hj; linarith
  have C' := jnear.mono fun _ hu => (Real.sqrt_pos.mpr hu).ne'
  refine ⟨⟨ee,g0,g2.2.le⟩, affine, ⟨⟨⟨dd,g0⟩, C⟩,C'⟩, _, der, ?_⟩
  change (Real.sqrt A*(Real.sqrt Q)⁻¹) =
    4*(env "e")⁻¹*(Real.sqrt L)*((Real.sqrt A)^2*(Real.sqrt (J (Real.sqrt A)))⁻¹) * (env "e"/(2*Real.sqrt A))
  rw [js]
  field_simp [ee,qs,(Real.sqrt_pos.mpr ap).ne',(Real.sqrt_pos.mpr lp).ne']
  norm_num

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.IntegrationFindings

open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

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

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section

open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

end

section

open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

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

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

/-- 1.2.1.2 #64 fails over `ℝ` at `a = 0`, `e = 2`, `m = 1 / 2`, with `1` for every other
parameter: the integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting_not_holds_real : ¬rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting h (by simp [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting, List.lookup])
    (fun s => if s = "a" then 0 else if s = "e" then 2 else if s = "m" then 1 / 2 else 1)
    (by real_defined [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting, h0, h0.ne', pow_pos h0 2])
  real_defined [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting] at hΦ

end

section

open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

end

section

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

variable [CharZero 𝕜]

/-- Lowering the exponent of the quadratic. -/
theorem rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.body
      rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hm1, hd, he⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hD2 := hD.mono fun v hv => K.defined_add_two hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 1))⁻¹)).add
    (hΦ.const_mul (-(b * p * (d * e * (m + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_two m hDn, K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 1)) (mul_ne_zero he hm1)
  have hk1 := mul_inv_cancel₀ (a := d * e * (m + 1)) (mul_ne_zero (mul_ne_zero hd he) hm1)
  generalize (e * (m + 1))⁻¹ = k0 at hk0 ⊢
  generalize (d * e * (m + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hk1 hDi hQi h0 hd he hm1
  have h1 : p * (2 * c * d + -(b * e)) = 0 := mul_eq_zero.2 h0
  have hkk : k0 = d * k1 :=
    mul_left_cancel₀ (mul_ne_zero he hm1) (by linear_combination hk0 - hk1)
  linear_combination (-(U * W * (d + e * t) * Di)) * hk0 - U * W * hDi -
    p * U * W * (d + e * t) * Qi * (b + 2 * c * t) * hkk -
    U * W * (d + e * t) * Qi * k1 * t * h1

theorem rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule057LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Lowering the exponent of the quadratic, keeping the linear factor. -/
theorem rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.body
      rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hb, he, h1⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQm1 := hQ.mono fun v hv => K.defined_add_neg_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p) (1) (0) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul ((e * (m + 2 * p + 1))⁻¹)).add
    (hΦ.const_mul (-(d * p * (b ^ 2 + -(4 * a * c)) * (b * e * (m + 2 * p + 1))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_neg_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (m + 2 * p + 1)) (mul_ne_zero he h1)
  generalize (e * (m + 2 * p + 1))⁻¹ = k0 at hk0 ⊢
  have hk1 := mul_inv_cancel₀ (a := b * e * (m + 2 * p + 1))
    (mul_ne_zero (mul_ne_zero (hb) (he)) (h1))
  generalize (b * e * (m + 2 * p + 1))⁻¹ = k1 at hk1 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_zero, mul_one, zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  have hb' := mul_inv_cancel₀ hb
  clear * - hk0 hk1 hDi hQi h0 hb he h1 hb'
  have hh : p * (2 * c * d + -(b * e)) = 0 := mul_eq_zero.2 h0
  have hkk : k0 = b * k1 := mul_left_cancel₀ (mul_ne_zero he h1) (by linear_combination hk0 - hk1)
  linear_combination -(U * W * (d + e * t) * ((m + 1) * e * Di + p * (b + 2 * c * t) * Qi)) * hkk -
    k1 * U * W * b * e * (m + 1) * hDi - 4 * c * d * p * k1 * U * W * hQi +
    (k1 * U * W * Qi * t * (b + 2 * c * t) - 2 * k1 * U * W) * hh - U * W * hk1

theorem rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule058LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

/-- Raising the exponent of the quadratic, keeping the linear factor. -/
theorem rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.conditions rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.body
      rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.result rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m,
    env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨h0, hc, hp, hd⟩ := hcs
  obtain ⟨hD, hQ⟩ := hF
  have hD0 := hD.self_of_nhds; have hQ0 := hQ.self_of_nhds
  have hDn := K.ne_zero _ _ hD0; have hQn := K.ne_zero _ _ hQ0
  have he : e ≠ 0 := by
    rintro rfl
    have hd0 : d = 0 := by
      have h1 : (2 * c) * d = 0 := by linear_combination h0
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero two_ne_zero hc)
    exact hDn (by rw [hd0]; ring)
  have hD1 := hD.mono fun v hv => K.defined_add_one hv
  have hQ1 := hQ.mono fun v hv => K.defined_add_one hv
  refine ⟨by tauto, fun Φ hΦ => ⟨by tauto, ?_⟩⟩
  have h := ((hasDerivAt_linear_pow_mul_pow K (m' := m + 1) (p' := p + 1) (1) (1) hD0 hQ0
    (hasDerivAt_trinomial a b c t) (by simp) (by simp)).const_mul
      (2 * c * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)).add
    (hΦ.const_mul (-(2 * c * e * (m + 2 * p + 3) * (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹)))
  convert h using 1
  · funext v; simp only [Pi.add_apply]; ring
  simp only [K.pow_add_one p hQn]
  have hk0 := mul_inv_cancel₀ (a := e * (p + 1) * (b ^ 2 + -(4 * a * c)))
    (mul_ne_zero (mul_ne_zero (he) (hp)) (hd))
  generalize (e * (p + 1) * (b ^ 2 + -(4 * a * c)))⁻¹ = k0 at hk0 ⊢
  have hDi := mul_inv_cancel₀ hDn
  have hQi := mul_inv_cancel₀ hQn
  simp only [zpow_one, div_eq_mul_inverse]
  generalize P.pow (d + e * t) m = U, P.pow (a + b * t + c * t ^ 2) p = W
  generalize (d + e * t)⁻¹ = Di at hDi ⊢
  generalize (a + b * t + c * t ^ 2)⁻¹ = Qi at hQi ⊢
  clear * - hk0 hDi hQi h0
  grind

theorem rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_real : rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .real :=
  rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_complex : rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_02Version4_16Rule060LinearPowerTimesQuadraticPowerReduction_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Normalize the quadratic where the scaling is defined and the new root is off its cut. -/
def rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts : CalculusRule := { rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting with
  id := "integration.rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts"
  offCutComplex := [(.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2))))) (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))]
  description := "Scaled quadratic square-root rewriting away from the new branch cut" }

def rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads : List HeadSemantics := []

/-- Instance: `a = b = 2`, `c = d = e = 1`, `m = 1/2`, at `x = 1`. -/
theorem rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor
    ⟨rfl, rfl, rfl, rfl, rfl⟩ (by decide) (by simp [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts])
    (by simp [AllHeadsHaveMeaning, rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts.heads]) fun E _ env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L := InterpretationLaws.complexWithHeads E
  have hF := hF.self_of_nhds
  simp only [rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewritingAwayFromBranchCuts, rubi01_02_01_02Version4_16Rule064LinearPowerOverSqrtQuadraticRewriting, List.mem_singleton, forall_eq,
    List.cons_append, List.nil_append] at hc hF ⊢
  read_rule at hc hF ⊢
  try simp only [L.pow.pow_two, L.pow.pow_neg_one] at *
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "m" = m at hc hF ⊢
  casesm* _ ∧ _
  have hc0 : c ≠ 0 := by assumption
  generalize b ^ 2 + -1 * 4 * a * c = D at *
  have hD : D ≠ 0 := by assumption
  let W : ℂ → ℂ := fun x => a + b * x + c * x ^ 2
  let U : ℂ → ℂ := fun x => -1 * c * W x * D⁻¹
  have fac : ∀ x, U x = (-1 * c * D⁻¹) * W x := fun x => by dsimp [U]; ring
  have hk : -1 * c * D⁻¹ ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hc0) (inv_ne_zero hD)
  have hw : HasDerivAt W (b + c * (2 * t)) t := by
    simpa [W] using (((hasDerivAt_id' t).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).fun_pow 2).const_mul c)
  have slope : HasNonzeroDerivativeNear t U :=
    ((hasNonzeroDerivativeNear_of_quadratic hc0 (f := W) (fun _ => rfl)).const_mul hk).congr fac
  refine ⟨⟨.of_forall (fun _ => by first | exact hD | exact ⟨hD, trivial⟩ | tauto), slope⟩, fun cut => ?_⟩
  have hW : I.rootDefined (W t) 2 := by assumption
  have hU : I.rootDefined (U t) 2 := rootDefined_complex_of_mem_slitPlane E cut
  have u0 : U t ≠ 0 := Complex.slitPlane_ne_zero cut
  have w0 : W t ≠ 0 := fun h => u0 (by rw [fac, h, mul_zero])
  have uR := (L.root_sq_eq_and_root_ne_zero ⟨hU, u0⟩).2.2.2
  have wR := (L.root_sq_eq_and_root_ne_zero ⟨hW, w0⟩).2.2.2
  have eU : -1 * a * c * D⁻¹ + -1 * b * c * t * D⁻¹ + -1 * c ^ 2 * t ^ 2 * D⁻¹ = U t := by
    dsimp [U, W]
    ring
  refine ⟨?_, ?_, L.hasDerivAt_scaled_root_div_root_eq_zero hk hw hW w0 hU fac, ?_⟩
  all_goals try rw [eU]
  all_goals simp only [ne_eq, mul_eq_zero, inv_eq_zero, not_or, mul_inv, one_mul] at *
  all_goals try casesm* _ ∧ _
  all_goals try (solve | repeat' apply And.intro <;> first | assumption | trivial)
  generalize I.root (U t) 2 = R at uR ⊢
  generalize I.root (W t) 2 = S at wR ⊢
  field_simp

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution, rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h2 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule062OneOverProductOfSqrtLinearAndSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents

theorem OSR.Rubi.rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution_holds_real_integer_exponents : rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate) rfl [(.ne (.app2 .mul (.pow (.var "d") (.int 2)) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0))]
    (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution, rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate]) (by
      intro env h
      have h0 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      have h1 := h (.eq (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "e"))) (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      have h2 := h (.gt (.int 0) (.app2 .mul (.var "c") (.pow (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int (-1))))) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      have h3 := h (.ne (.var "d") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      have h4 := h (.ne (.var "b") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      have h5 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitution])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_01_02Version4_16Rule063SqrtLinearOverSqrtQuadraticSubstitutionNondegenerate_holds_real_integer_exponents

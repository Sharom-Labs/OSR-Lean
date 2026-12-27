module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter02.Section02_03.StatedRules036To051OfExpOfLinearInLinearOrQuadratic
public import OSR.Rubi.Chapter02.Section02_03.StatedRules053To076WithPowersOfLinearInExp
public import OSR.Rubi.Chapter02.Section02_03.StatedRules077To111AndUnreleasedRule090OfExpOfPowersOfLinearInLogAndGeneralForms
public import OSR.Toolkit.ExponentialBase
public import OSR.Toolkit.LinearCombination
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter02.Section02_03.Lemmas
import OSR.Rubi.Chapter02.Section02_03.StatedRules001To035OfExpOfLinearOrBinomialInLinear
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LocallyInteger
import OSR.Toolkit.PolynomialDerivatives
import OSR.Toolkit.ReductionExponent
import OSR.Toolkit.ReductionFormula
import OSR.Toolkit.SubstitutionRule
import OSR.Toolkit.Syntax
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

def Section02_03.leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | k => k

end

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

def rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.var "G") (.app2 .mul (.var "h") (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))))) (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x")))))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .mul (.var "e") (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p")))
  result := (.app2 .mul (.pow (.var "G") (.app2 .mul (.app2 .add (.var "f") (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "c")) (.var "g")) (.pow (.var "d") (.int (-1))))) (.var "h"))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.pow (.var "H") (.app2 .mul (.var "t") (.app2 .add (.var "r") (.app2 .mul (.var "s") (.var "x"))))) (.pow (.app2 .add (.var "b") (.app2 .mul (.var "a") (.pow (.var "F") (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "c") (.app2 .mul (.var "d") (.var "x"))))))) (.var "p"))))]
  independent := ["F", "G", "H", "a", "b", "c", "d", "e", "f", "g", "h", "r", "s", "t", "p"]
  conditions := [.eq (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.var "d") (.var "e")) (.var "p")) (.app1 .ln (.var "F"))) (.app2 .mul (.app2 .mul (.var "g") (.var "h")) (.app1 .ln (.var "G")))) (.int 0),
    .int (.var "p"),
    .ne (.var "d") (.int 0)]
  priority := 3680
  description := "RUBI 2.3 #54"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:2 Exponentials/2.3 Miscellaneous exponentials:54" "2 Exponentials/2.3 Miscellaneous exponentials.m#54"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_real_integer_exponents : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.conditions rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.body rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.result rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.integrals
  refine scaled_rewriting_holds_with_definedness (I := FieldInterpretation.real) _ (rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.integrals[0]!.2) (Section02_03.leftFactorOrSelf rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate])
  simp [Condition.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate])
  simp [Condition.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : FieldInterpretation.real.toInt? (0:ℝ) = some 0 := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have im1 : FieldInterpretation.real.toInt? (-1:ℝ) = some (-1) := (FieldInterpretation.real.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (FieldInterpretation.real.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (FieldInterpretation.real.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (slope_eq_zero_of_eventually_int Toolkit.one_le_norm_intCast_real hiF)).resolve_right gd
  have hh := slope_eq_zero_of_eventually_int Toolkit.one_le_norm_intCast_real hiG
  have eg (w : ℝ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (FieldInterpretation.real.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, Section02_03.leftFactorOrSelf, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, eval, Section02_03.leftFactorOrSelf, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_complex_integer_exponents : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.Holds .complex := by
  show ReductionHolds FieldInterpretation.complex "x" rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.conditions rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.body rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.result rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.integrals
  refine scaled_rewriting_holds_with_definedness (I := FieldInterpretation.complex) _ (rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.integrals[0]!.2) (Section02_03.leftFactorOrSelf rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.result) (by decide) ?_
  intro env hc t hF
  have gd := hc (.ne (.var "d") (.int 0)) (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate])
  simp [Condition.Holds, Defined, eval] at gd
  have gp := hc (.int (.var "p")) (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate])
  simp [Condition.Holds, Defined, eval] at gp
  obtain ⟨p,hp⟩ := gp
  have i0 : FieldInterpretation.complex.toInt? (0:ℂ) = some 0 := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have im1 : FieldInterpretation.complex.toInt? (-1:ℂ) = some (-1) := (FieldInterpretation.complex.toInt?_eq _ _).mpr (by norm_num)
  have hiG : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "h"*(env "f"+env "g"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.1.1
    exact ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).mp hk⟩
  have hiF : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, env "e"*(env "c"+env "d"*w) = n := by
    filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, hp] at hw
    obtain ⟨k,hk,_⟩ := hw.2.1
    exact ⟨k, (FieldInterpretation.complex.toInt?_eq _ _).mp hk⟩
  have he : env "e" = 0 := (mul_eq_zero.mp (slope_eq_zero_of_eventually_int Toolkit.one_le_norm_intCast_complex hiF)).resolve_right gd
  have hh := slope_eq_zero_of_eventually_int Toolkit.one_le_norm_intCast_complex hiG
  have eg (w : ℂ) : env "h"*(env "f"+env "g"*w) = env "h"*env "f" := by
    linear_combination w*hh
  have coeff : (env "f" + -(env "c" * env "g" * (env "d")⁻¹)) * env "h" =
      env "h"*env "f" := by linear_combination -(env "c"/env "d")*hh
  obtain ⟨j,hj⟩ := hiG.self_of_nhds
  rw [eg] at hj
  have hj' := (FieldInterpretation.complex.toInt?_eq _ _).mpr hj
  have hd := hF.self_of_nhds
  trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, he, hp, i0, im1, eg, hj'] at hd
  refine ⟨?_, ?_, ?_⟩
  · trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, Section02_03.leftFactorOrSelf, im1, coeff, hj']
    tauto
  · filter_upwards [hF] with w hw
    trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, Defined, eval, he, hp, i0, im1, eg, hj', add_comm (env "a") (env "b")] at hw ⊢
    tauto
  · trigSimp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, eval, Section02_03.leftFactorOrSelf, he, hp, i0, im1, eg, hj', coeff, add_comm (env "a") (env "b")]
    ring

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi02_03Rule036LinearPowerTimesExpOfLinearInLinearRewriting _root_.OSR.Rubi.rubi02_03Rule037LinearPowerTimesExpOfLinearInLinearRewriting
  _root_.OSR.Rubi.rubi02_03Rule012ExpOfBinomialInLinearReductionListCopy
  _root_.OSR.Rubi.rubi02_03Rule027LinearPowerTimesExpOfQuadraticBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule028LinearPowerTimesExpOfBinomialInLinearReductionListCopy _root_.OSR.Rubi.rubi02_03Rule030LinearPowerTimesExpOfBinomialInLinearReduction
  _root_.OSR.Rubi.rubi02_03Rule039LinearPowerTimesExpOfLinearInLinearReduction _root_.OSR.Rubi.rubi02_03Rule041ExpOfQuadraticRewriting _root_.OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting
  _root_.OSR.Rubi.rubi02_03Rule083FunctionTimesExpOfLinearInFunctionRewriting
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- #54: `G^(h (f + g x))` is absorbed when `d e p ln F + g h ln G = 0`. -/
theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (rigid : ∀ (F : 𝕜) (q : 𝕜 → 𝕜) (t : 𝕜), ContinuousAt q t →
      (∀ᶠ v in 𝓝 t, P.powDefined F (q v)) →
        (I.lnDefined F ∧ ∀ p, P.powDefined F p) ∨ ∀ᶠ v in 𝓝 t, q v = q t)
    (laws : ∀ F : 𝕜, (I.lnDefined F → F ≠ 0 ∧ (∀ p, P.pow F p ≠ 0) ∧
      (∀ (s : 𝕜) (k : ℤ), P.pow F (s * k) = P.pow F s ^ k) ∧
      ∀ G, I.lnDefined G → ∀ p q r, q * I.ln G = r * I.ln F →
        P.pow G (p + q) = P.pow G p * P.pow F r) ∧
      ∀ p, P.powDefined F p → P.powDefined F (-p)) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.conditions
      rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.body
      rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.result rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "p" = p, env "r" = r, env
    "s" = s, env "t" = u at *
  simp only [K.pow_neg_one] at *
  obtain ⟨⟨⟨hLF, hLG⟩, hr⟩, ⟨k, hk⟩, hd⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨⟨hG, hH⟩, hF, hA⟩ := hF
  obtain ⟨-, hY, hZ, -⟩ := (laws F).1 hLF
  have e1 (s : 𝕜) : P.pow F (-s) = (P.pow F s)⁻¹ := by simpa using hZ s (-1)
  have e2 (y : 𝕜) (hy : y ≠ 0) : b + a * y⁻¹ = (a + b * y) * y⁻¹ := by
    field_simp
    ring
  have hB (x : 𝕜) (h : P.powDefined (a + b * P.pow F (e * (c + d * x))) k) :
      P.powDefined (b + a * P.pow F (-(e * (c + d * x)))) k := by
    rw [e1, e2 _ (hY _)]
    exact K.int_defined _ k (mul_ne_zero (K.ne_zero _ _ h) (inv_ne_zero (hY _)))
  refine ⟨⟨hH, hF.mono fun x h => (laws F).2 _ h, hA.mono hB⟩, fun Φ h1 => ⟨⟨Or.inl hd, ?_⟩, ?_⟩⟩
  · rcases rigid G (fun v => h * (f + g * v)) t (by fun_prop) hG with h2 | h2
    · exact h2.2 _
    · have h3 : h * g = 0 := ((Toolkit.hasDerivAt_const_add_mul_variable f g t).const_mul h).unique
        ((hasDerivAt_const t _).congr_of_eventuallyEq h2)
      have h4 : (f + -(c * g * d⁻¹)) * h = h * (f + g * t) := by
        linear_combination (-(c * d⁻¹) - t) * h3
      exact h4 ▸ hG.self_of_nhds
  · refine (h1.const_mul _).congr_deriv ?_
    have h5 : h * (f + g * t) = (f + -(c * g * d⁻¹)) * h + g * h * (c + d * t) * d⁻¹ := by
      field_simp
      ring
    have h6 : g * h * (c + d * t) * d⁻¹ * I.ln G = -(e * (c + d * t)) * k * I.ln F := by
      field_simp
      linear_combination (c + d * t) * hr
    rw [h5, ((laws F).1 hLF).2.2.2 G hLG _ _ _ h6, hZ, K.pow_int, K.pow_int, e1, e2 _ (hY _),
      mul_zpow]
    ring

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_real : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.HoldsForAllExponents .real :=
  rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section02_03.real_powDefined_forall_or_exponent_eventually_constant Section02_03.real_exponential_base_laws

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_off_all_cuts : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.HoldsOffAllCuts .complex :=
  rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Section02_03.complex_powDefined_forall_or_exponent_eventually_constant
    Section02_03.complex_exponential_base_laws

theorem rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_complex : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G", "H"] ["e", "h", "t"] (by decide) rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 2.3 #50: rewriting as the same integral. -/
theorem rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.conditions
      rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.body rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.result
      rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env
    "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated_holds_real : rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated_holds_complex : rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G"] ["e", "h"] (by decide) <|
  rubi02_03Rule057ExpTimesPowerOfLinearInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 2.3 #55: rewriting as the same integral. -/
theorem rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.conditions
      rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.body rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.result
      rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "F" = F, env "G" = G, env "H" = H, env "a" = a, env "b" = b, env "c" = c, env
    "d" = d, env "e" = e, env "f" = f, env "g" = g, env "h" = h, env "n" = n, env "p" = p, env
    "r" = r, env "s" = s at *
  try simp only [K.pow_two, K.pow_neg_one] at *
  tauto

theorem rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_real : rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .real :=
  rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_complex : rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G", "H"] ["e", "h", "t"] (by decide) <|
  rubi02_03Rule066TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

omit [CharZero 𝕜] in
/-- 2.3 #62: rewriting as the same integral. -/
theorem rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.conditions
      rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.body rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.result
      rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.integrals := by
  intro env _ t hF
  simp [rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hF ⊢
  generalize env "F" = F, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env
    "g" = g, env "n" = n at *
  simp only [K.pow_two] at *
  tauto

theorem rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting_holds_real : rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.HoldsForAllExponents .real :=
  rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting_holds_complex : rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["g"] (by decide) <|
  rubi02_03Rule077ExpOfLinearPowerOverQuadraticRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

end

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common Filter Topology

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated_holds_real : rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated_holds_complex : rubi02_03Rule051LinearPowerTimesExpOfQuadraticUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["v0", "v1", "v2"] (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluated_holds_real : rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluated_holds_complex : rubi02_03Rule060ExpTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G"] ["e", "h"] (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_real : rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .real :=
  reductionHoldsForAllExponents_self (by decide)

theorem rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluated_holds_complex : rubi02_03Rule069TwoExpsTimesPowerOfLinearInExpUnevaluated.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G", "H"] ["e", "h", "t"] (by decide) <|
  reductionHoldsForAllExponents_self (by decide)

end

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting_holds_complex : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F", "G", "H"] ["e", "h", "t"] (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting, rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate]) (by simp)
    rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting_holds_real : rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate) rfl []
    (by simp [rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewriting, rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate]) (by simp)
    rubi02_03Rule065TwoExpsTimesPowerOfLinearInExpRewritingNondegenerate_holds_real.off_all_cuts_real

/-! ### Results that are linear combinations of integrals -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Rubi.Stated.Common
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- RUBI 2.3 #99, with b^2 - 4 a c ≥ 0. -/
def rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "a", "b", "F", "u0", "u1", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203380
  description := "RUBI 2.3 #99"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:99" "2 Exponentials/2.3 Miscellaneous exponentials.m#99"

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.conditions rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.body rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.result rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "a" = a, env "b" = b, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨H7, ⟨H8, H9⟩, H10⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H10 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H10 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨(L.rootDefined_of_nonneg _ Hg2), H8⟩, hn4⟩, hp1.1, ⟨(L.rootDefined_of_nonneg _ Hg2), H8⟩,
      hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg2), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg2), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_real : rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .real := rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_off_all_cuts : rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate.HoldsOffAllCuts .complex := rubi02_03Rule072LinearPowerOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 2.3 #100, with b^2 - 4 a c ≥ 0. -/
def rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203381
  description := "RUBI 2.3 #100"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:100" "2 Exponentials/2.3 Miscellaneous exponentials.m#100"

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.conditions rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.body rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.result rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "F" = F, env "u0" = u0, env "u1" = u1,
      env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, Hg2⟩ := hc
  obtain ⟨⟨H7, H8⟩, ⟨H9, H10⟩, H11⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H8 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H11 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H11 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H5)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨⟨hp1.1, H8⟩, ⟨(L.rootDefined_of_nonneg _ Hg2), H8⟩, hn4⟩, ⟨hp1.1, H8⟩,
      ⟨(L.rootDefined_of_nonneg _ Hg2), H8⟩, hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg2),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩, (L.rootDefined_of_nonneg _ Hg2),
      (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_real : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .real := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_off_all_cuts : rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate.HoldsOffAllCuts .complex := rubi02_03Rule073LinearPowerTimesExpOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

/-- RUBI 2.3 #101, with b^2 - 4 a c ≥ 0. -/
def rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate : CalculusRule where
  id := "integration.rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate"; legacyId := some "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.app2 .add (.var "h") (.app2 .mul (.var "i") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.app2 .mul (.var "c") (.pow (.var "F") (.app2 .mul (.int 2) (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x"))))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.var "i")) (.var "I1")) (.app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "h")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "i"))) (.pow (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)) (.int (-1)))) (.app2 .mul (.int (-1)) (.var "i")))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .mul (.int (-1)) (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .add (.var "f") (.app2 .mul (.var "g") (.var "x"))) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.pow (.var "F") (.app2 .add (.var "u0") (.app2 .mul (.var "u1") (.var "x")))))) (.int (-1)))))]
  independent := ["f", "g", "m", "h", "i", "F", "u0", "u1", "a", "b", "c"]
  conditions := [.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 0),
    .ne (.var "u1") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "h") (.int 0),
    .ne (.var "i") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.var "F") (.int 1),
    .ge (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)]
  priority := 203382
  description := "RUBI 2.3 #101"
  provenance := migratedListProvenance "rubi:2 Exponentials/2.3 Miscellaneous exponentials:101" "2 Exponentials/2.3 Miscellaneous exponentials.m#101"

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.conditions rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.body rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.result rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed,
    String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self,
    ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and,
    false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "f" = f, env "g" = g, env "m" = m, env "h" = h, env "i" = i, env "F" = F,
      env "u0" = u0, env "u1" = u1, env "a" = a, env "b" = b, env "c" = c at *
  obtain ⟨H1, ⟨k1, rfl⟩, Hg1, H2, H3, H4, H5, H6, H7, H8, Hg2⟩ := hc
  obtain ⟨⟨H9, H10⟩, ⟨H11, H12⟩, H13⟩ := hF
  have hp1 := L.pow_eq_of_zpow_eq (v := f + g * x) (e := (k1 : 𝕜)) (r := (f + g
      * x) ^ k1) k1 (L.pow.ne_zero _ _ H9)
      (by ring) (rfl)
  have hp2 := L.shift (v := F) (e := 2 * (u0 + u1 * x)) (r := P.pow F (u0 + u1 * x) ^ 2) 2 0 H10 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H13 ⊢
  have hn1 : P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x)
      * b + a ≠ 0 := fun h => H13 (by linear_combination h)
  have hn2 : 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) ≠ 0 := by
    rw [show 4 * c * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) = 4 * c
        * (P.pow F (u0 + u1 * x) ^ 2 * c + P.pow F (u0 + u1 * x) * b + a) by ring]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (H7)) (hn1)
  have hn3 : 2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn4 : b + -1 * I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn3 (by linear_combination h)
  have hn5 : 2 * P.pow F (u0 + u1 * x) * c + b + I.root (b ^ 2 + -1 * 4 * a
      * c) 2 ≠ 0 := fun h => hn2 (by
    linear_combination (2 * P.pow F (u0 + u1 * x) * c + b - I.root (b ^ 2 + -1 * 4 * a * c) 2)
        * h + 1 * L.root_sq _ (L.rootDefined_of_nonneg _ Hg2))
  have hn6 : b + I.root (b ^ 2 + -1 * 4 * a * c) 2 + 2 * c * P.pow F (u0 + u1
      * x) ≠ 0 := fun h => hn5 (by linear_combination h)
  refine ⟨⟨⟨hp1.1, ⟨(L.rootDefined_of_nonneg _ Hg2), H10⟩, hn4⟩, hp1.1, ⟨(L.rootDefined_of_nonneg _ Hg2), H10⟩,
      hn6⟩, ⟨⟨(L.rootDefined_of_nonneg _ Hg2), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩,
      (L.rootDefined_of_nonneg _ Hg2), (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)⟩, ?_⟩
  have hx1 : I.root (b ^ 2 + -1 * 4 * a * c) 2 ≠ 0 := (L.root_ne_zero (L.rootDefined_of_nonneg _ Hg2) H1)
  have hs1 := L.root_sq _ (L.rootDefined_of_nonneg _ Hg2)
  generalize P.pow F (u0 + u1 * x) = X1 at *
  generalize (f + g * x) ^ k1 = X2 at *
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = X3 at *
  have hd_hs1 : ((-1) * 4 * c) ≠ 0 := by simp only [ne_eq, mul_eq_zero, neg_eq_zero,
      OfNat.ofNat_ne_zero, one_ne_zero, not_false_eq_true, or_self, *]
  obtain rfl : a = (-b ^ 2 + X3 ^ 2) / ((-1) * 4
      * c) := (eq_div_iff hd_hs1).2 (by linear_combination -hs1)
  generalize eD1 : b + -1 * X3 + 2 * c * X1 = D1 at *
  generalize eD2 : b + X3 + 2 * c * X1 = D2 at *
  generalize eD3 : (-b ^ 2 + X3 ^ 2) / ((-1) * 4 * c) + b * X1 + c * X1 ^ 2 = D3 at *
  field_simp
  subst eD1 eD2 eD3
  field_simp
  ring

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_real : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.HoldsForAllExponents .real := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.real

theorem rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_off_all_cuts : rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate.HoldsOffAllCuts .complex := rubi02_03Rule074LinearPowerTimesLinearInExpOverLinearInExpExpansionNondegenerate_holds_of_laws InterpretationLaws.complex

theorem rubi02_03Rule076FunctionOverLinearInExpRewriting_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule076FunctionOverLinearInExpRewriting.conditions rubi02_03Rule076FunctionOverLinearInExpRewriting.body rubi02_03Rule076FunctionOverLinearInExpRewriting.result rubi02_03Rule076FunctionOverLinearInExpRewriting.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi02_03Rule076FunctionOverLinearInExpRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, true_and, and_true, Bool.and_false, Bool.false_eq_true,
    false_and, false_or, Int.reduceNeg, Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one,
    Int.cast_neg, Int.cast_one, Int.cast_ofNat, Int.cast_zero] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "F" = F, env "v0" = v0, env "v1" = v1, env "c" = c at *
  obtain ⟨H1, H2, H3, H4, H5⟩ := hc
  obtain ⟨H6, ⟨H7, H8⟩, H9⟩ := hF
  have hp1 := L.shift (v := F) (e := -1 * (v0 + v1 * x)) (r := (P.pow F (v0 + v1
      * x))⁻¹) (-1) 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp2 := L.shift (v := F) (e := 2 * (v0 + v1 * x)) (r := P.pow F (v0 + v1 * x) ^ 2) 2 0 H7 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2] at H9 ⊢
  have hx1 : P.pow F (v0 + v1 * x) ≠ 0 := (L.pow_ne H7)
  have hn1 : P.pow F (v0 + v1 * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c ≠ 0 := fun h => H9 (by
    rw [show a + b * P.pow F (v0 + v1 * x) + c * (P.pow F (v0 + v1 * x))⁻¹ = (P.pow F (v0 + v1
        * x) ^ 2 * b + P.pow F (v0 + v1 * x) * a + c) * (1 / P.pow F (v0 + v1
        * x)) by (generalize P.pow F (v0 + v1 * x) = X1 at *; field_simp; ring), h, zero_mul])
  have hn2 : c + a * P.pow F (v0 + v1 * x) + b * P.pow F (v0 + v1
      * x) ^ 2 ≠ 0 := fun h => hn1 (by linear_combination h)
  refine ⟨⟨⟨H6, H7⟩, ⟨H7, hp2.1⟩, hn2⟩, ?_⟩
  generalize P.pow F (v0 + v1 * x) = X1 at *
  generalize I.ext.fn "u" [x] = X2 at *
  generalize eD1 : c + a * X1 + b * X1 ^ 2 = D1 at *
  generalize eD2 : a + b * X1 + c * X1⁻¹ = D2 at *
  field_simp
  subst eD1 eD2
  field_simp
  ring

theorem rubi02_03Rule076FunctionOverLinearInExpRewriting_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule076FunctionOverLinearInExpRewriting.heads rubi02_03Rule076FunctionOverLinearInExpRewriting .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule076FunctionOverLinearInExpRewriting.heads], fun E _ => rubi02_03Rule076FunctionOverLinearInExpRewriting_holds_of_laws (InterpretationLaws.realWithHeads E)⟩

theorem rubi02_03Rule076FunctionOverLinearInExpRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi02_03Rule076FunctionOverLinearInExpRewriting.heads rubi02_03Rule076FunctionOverLinearInExpRewriting .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["v0", "v1"] (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi02_03Rule076FunctionOverLinearInExpRewriting.heads], fun E _ => rubi02_03Rule076FunctionOverLinearInExpRewriting_holds_of_laws (InterpretationLaws.complexWithHeads E)⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.conditions rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.body rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.result rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "F" = F, env "e" = e, env "c" = c, env "d" = d, env "a" = a, env "n" = n,
      env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8⟩ := hc
  obtain ⟨H9, ⟨H10, H11⟩, H12⟩ := hF
  have hp1 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1 * 1) (r := P.pow x n * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2]
  have hp3 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d * x))) p * (a
      * P.pow x n + b * P.pow F (e * (c + d * x)))) 1 1 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp4 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1 + -1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d
      * x))) p) 1 0 H12 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp4.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H3) (H2)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H8))
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : b * d * e * (p + 1) * I.ln F ≠ 0 := by
    rw [show b * d * e * (p + 1) * I.ln F = b * d * e * I.ln F * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)) (hn2)) (hn3)
  have hn5 : b * d * e * I.ln F ≠ 0 := by
    rw [show b * d * e * I.ln F = b * d * e * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H6) (H3)) (H2)) (hn2)
  refine ⟨⟨hp2.1, ⟨H10, H9⟩, H12⟩, ⟨⟨⟨⟨⟨H10, H9⟩, hp3.1⟩, hb1, hn4⟩, hb1, hn5⟩,
      ⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      ⟨⟨⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x n = X1 at *
  generalize P.pow F (e * (c + d * x)) = X2 at *
  generalize P.pow (a * X1 + b * X2) p = X3 at *
  generalize I.ln F = X4 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction_holds_real : rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .real := rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction_holds_complex : rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e"] (by decide) <| rubi02_03Rule070ExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

theorem rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (K : ExponentialBaseLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.conditions rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.body rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.result rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.integrals := by
  refine L.reduction_holds_with_exponentials (derivative% rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction) rfl (by decide) fun env hc x hF hN => ?_
  simp only [rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
    not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and,
    and_true, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_zero, IsDifferentiableTerm, IsDifferentiableExponentialTerm] at hc hF hN ⊢
  generalize env "m" = m, env "F" = F, env "e" = e, env "c" = c, env "d" = d, env "a" = a,
      env "n" = n, env "b" = b, env "p" = p at *
  obtain ⟨H1, H2, H3, H4, H5, H6, H7, H8, H9⟩ := hc
  obtain ⟨⟨H10, H11⟩, ⟨H12, H13⟩, H14⟩ := hF
  have hp1 := L.shift (v := x) (e := m + -1) (r := P.pow x m * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp2 := L.shift (v := x) (e := n + -1) (r := P.pow x n * x⁻¹) 1 (-1) H12 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp3 := L.pow_eq_of_two_exponent_integer_shift (v := x) (e := m + n + -1 * 1) (r := P.pow x m * P.pow x n
      * x⁻¹) 1 1 (-1) H10 H12
      rfl (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  have hp4 := L.shift (v := x) (e := m + -1 * 1) (r := P.pow x m * x⁻¹) 1 (-1) H10 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2]
  have hp5 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d * x))) p * (a
      * P.pow x n + b * P.pow F (e * (c + d * x)))) 1 1 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_one])
  have hp6 := L.shift (v := a * P.pow x n + b * P.pow F (e * (c + d
      * x))) (e := p + 1 + -1) (r := P.pow (a * P.pow x n + b * P.pow F (e * (c + d
      * x))) p) 1 0 H14 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, pow_one, mul_one])
  simp only [hp5.2, hp6.2]
  have hn1 : d * e ≠ 0 := by
    rw [show d * e = d * e by ring]
    exact mul_ne_zero (H4) (H3)
  obtain ⟨hb1, hb1p⟩ := K.defined F (c * e) (d * e) 0 x
      (hN.mono fun v hv => Eq.mp (congrArg (P.powDefined _) (by ring)) hv.1.2) (Or.inl hn1)
  have hn2 : I.ln F ≠ 0 := K.ln_ne _ hb1 (sub_ne_zero.1 (sub_ne_zero.2 H9))
  have hn3 : p + 1 ≠ 0 := fun h => (sub_ne_zero.2 H1) (by linear_combination h)
  have hn4 : b * d * e * (p + 1) * I.ln F ≠ 0 := by
    rw [show b * d * e * (p + 1) * I.ln F = b * d * e * I.ln F * (p + 1) by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (H7) (H4)) (H3)) (hn2)) (hn3)
  have hn5 : b * d * e * I.ln F ≠ 0 := by
    rw [show b * d * e * I.ln F = b * d * e * I.ln F by ring]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (H7) (H4)) (H3)) (hn2)
  refine ⟨⟨⟨hp3.1, ⟨H12, H11⟩, H14⟩, hp4.1, ⟨H12, H11⟩, hp5.1⟩, ⟨⟨⟨⟨⟨H10, ⟨H12, H11⟩, hp5.1⟩, hb1,
      hn4⟩, hb1, hn5⟩, hb1, hn4⟩, ⟨⟨fun h => absurd h (by decide), fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ⟨⟨⟨fun h => absurd h (by decide),
      ⟨fun h => absurd h (by decide), fun _ => ⟨rfl, hb1, hb1p⟩⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, fun h => absurd h (by decide)⟩,
      fun h => absurd h (by decide)⟩, ?_⟩
  have hx1 : x ≠ 0 := (L.pow.ne_zero _ _ H10)
  have hn6 : p + 1 ≠ 0 := fun h => hn3 (by linear_combination h)
  generalize P.pow x m = X1 at *
  generalize P.pow x n = X2 at *
  generalize P.pow F (e * (c + d * x)) = X3 at *
  generalize P.pow (a * X2 + b * X3) p = X4 at *
  generalize I.ln F = X5 at *
  generalize eD1 : p + 1 = D1 at *
  field_simp
  subst eD1
  ring

theorem rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction_holds_real : rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .real := rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws InterpretationLaws.real (.real .none)

theorem rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction_holds_complex : rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction.HoldsForAllExponents .complex := OSR.FractionalPower.holdsForAllExponents_of_doubled_exponents ["F"] ["e"] (by decide) <| rubi02_03Rule071XPowerTimesExpTimesPowerOfSumOfXPowerAndExpReduction_holds_of_laws InterpretationLaws.complex
    (.complex .none)

end

end OSR.Rubi

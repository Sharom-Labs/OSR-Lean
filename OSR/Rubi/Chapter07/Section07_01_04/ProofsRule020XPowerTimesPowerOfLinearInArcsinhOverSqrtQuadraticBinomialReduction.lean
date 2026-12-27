module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_01_04.StatedRules001To030
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.Toolkit.IntegerPowerSteps
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.InverseHyperbolicSine
import OSR.Toolkit.NonzeroLinears
import OSR.Toolkit.RealDerivatives
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 7.1.4: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.IntegrationFindings
open OSR.Toolkit (provenanceFromIntegrationRulesAndRubi)

/-- integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy with non-degeneracy conditions (numerically checked) -/
def rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate"; legacyId := some "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))
  result := (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.var "f") (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))))) (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .mul (.var "e") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "f")) (.var "n")) (.pow (.app2 .mul (.var "c") (.var "m")) (.int (-1)))) (.app2 .mul (.app2 .root (.app2 .add (.int 1) (.app2 .mul (.pow (.var "c") (.int 2)) (.pow (.var "x") (.int 2)))) (.int 2)) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1))))) (.var "I1"))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "f") (.int 2))) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.pow (.var "c") (.int 2)) (.var "m")) (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.app2 .add (.var "n") (.app2 .mul (.int (-1)) (.int 1)))))),
    ("I2", (.app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "f") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 2)))) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arcsinh (.app2 .mul (.var "c") (.var "x"))))) (.var "n"))) (.pow (.app2 .root (.app2 .add (.var "d") (.app2 .mul (.var "e") (.pow (.var "x") (.int 2)))) (.int 2)) (.int (-1)))))]
  independent := ["a", "b", "c", "d", "e", "f", "m", "n"]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")),
    .gt (.var "n") (.int 0),
    .int (.var "m"),
    .gt (.var "m") (.int 1),
    .ne (.app2 .mul (.var "e") (.var "m")) (.int 0)]
  priority := 12325
  description := "RUBI 7.1.4 #17"
  provenance := Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n:17" "7 Inverse hyperbolic functions/7.1 Inverse hyperbolic sine/7.1.4 (f x)^m (d+e x^2)^p (a+b arcsinh(c x))^n.m#17"

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "ruleNorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| ruleNorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.Holds .real := by
  show ReductionHolds FieldInterpretation.real "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals
  intro env hc t hF
  have ii : intValue? (2:ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im : intValue? (-1:ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  rcases hm : intValue? (env "m") with _ | m
  · have H := hF.self_of_nhds
    ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hm] at H
  rcases hn : intValue? (env "n") with _ | n
  · have H := hF.self_of_nhds
    ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, hn] at H
  have em := (intValue?_eq_some_iff _ _).mp hm
  have en := (intValue?_eq_some_iff _ _).mp hn
  have hm1 : intValue? (env "m"+ -1) = some (m-1) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hm2 : intValue? (env "m"+ -2) = some (m-2) := (intValue?_eq_some_iff _ _).2 (by rw [em]; push_cast; ring)
  have hn1 : intValue? (env "n"+ -1) = some (n-1) := (intValue?_eq_some_iff _ _).2 (by rw [en]; push_cast; ring)
  have g0 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[0]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g1 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[1]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g3 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[3]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  have g4 := hc _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions[4]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
  ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real, ii, im] at g0 g1 g3 g4
  have mpos : (1:ℤ) < m := by rw [em] at g3; exact_mod_cast g3
  have npos : (0:ℤ) < n := by rw [en] at g1; exact_mod_cast g1
  have hD := hF.self_of_nhds
  ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ii, im, hm, hn] at hD
  have radpos : 0 < env "d"+env "e"*t^2 := by
    by_contra! h
    have hh := Real.sqrt_eq_zero'.2 h
    tauto
  have fac (x : ℝ) : env "d"+env "e"*x^2 = env "d"*(1+env "c"^2*x^2) := by rw [g0]; ring
  have positive (x : ℝ) : 0 < 1+env "c"^2*x^2 := by positivity
  have dpos : 0 < env "d" := (mul_pos_iff_of_pos_right (positive t)).mp ((fac t) ▸ radpos)
  have cne : env "c" ≠ 0 := by intro hz; simp [hz] at g0; exact g4.1 g0
  have roots (x : ℝ) : Real.sqrt (env "d"+env "e"*x^2) =
      Real.sqrt (env "d")*Real.sqrt (1+env "c"^2*x^2) := by rw [fac, Real.sqrt_mul dpos.le]
  have hroots (x : ℝ) : Real.sqrt (1+env "c"^2*x^2) ≠ 0 := (Real.sqrt_pos.2 (positive x)).ne'
  have rd := (Real.sqrt_pos.2 dpos).ne'
  constructor
  · intro i hi
    simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate] at hi
    rcases hi with rfl | rfl <;> filter_upwards [hF] with v hv <;>
      ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, Defined, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢ <;> grind only
  · intro Φ hΦ
    have hI := hΦ _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[0]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    have hJ := hΦ _ (show rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals[1]! ∈ rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate])
    constructor
    · filter_upwards [hF] with v hv
      have hh := positive v
      ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, assignmentWithIntegralValues, Defined, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hv ⊢
      grind only
    · ruleNorm [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, assignmentWithIntegralValues, eval, FieldInterpretation.real, ii, im, hm, hn, hm1, hm2, hn1] at hI hJ ⊢
      have ratio (w : ℝ) : Real.sqrt (1+env "c"^2*w^2) * (Real.sqrt (env "d"+env "e"*w^2))⁻¹ =
          (Real.sqrt (env "d"))⁻¹ := by rw [roots]; field_simp [rd, hroots w]
      simp only [ratio]
      have hl := (hasDerivAt_id t).const_mul (env "f")
      have hp := (hasDerivAt_zpow (m-1) (env "f"*t) (Or.inr (by omega))).comp t hl
      have hd := (((hasDerivAt_id t).pow 2).const_mul (env "e")).const_add (env "d")
      have hroot := hd.sqrt radpos.ne'
      have ha := (((RealDerivatives.hasStrictDerivAt_arsinh (env "c"*t)).hasDerivAt.comp t
        ((hasDerivAt_id t).const_mul (env "c"))).const_mul (env "b")).const_add (env "a")
      have hu := (hasDerivAt_zpow n (env "a"+env "b"*Real.arsinh (env "c"*t)) (Or.inr (by omega))).comp t ha
      have hE := ((((hp.const_mul (env "f")).mul hroot).mul hu).mul_const ((env "m")⁻¹*(env "e")⁻¹))
      have hC := (hI.const_mul (env "b"*env "f"*env "n"*((env "m")⁻¹*(env "c")⁻¹)*(Real.sqrt (env "d"))⁻¹)).neg
      have hK := (hJ.const_mul (env "f"^2*(env "m"+ -1)*((env "m")⁻¹*(env "c"^2)⁻¹))).neg
      apply ((hE.add hC).add hK).congr_deriv
      ruleNorm [Function.comp_apply, id_eq, Pi.pow_apply, Pi.mul_apply, mul_pow, ← em, ← en]
      have hx1 : (env "f"*t)^(m-1) = (env "f"*t)^(m-2)*(env "f"*t) := by
        simpa only [show m-2+1=m-1 by omega] using (real_zpow_add_one_of_neg_imp_ne_zero (x:=env "f"*t) (m:=m-2) (by omega))
      have hx := zpow_eq_zpow_pred_mul_self (x:=env "f"*t) (k:=m) (by omega)
      have hn' := zpow_eq_zpow_pred_mul_self (x:=env "a"+env "b"*Real.arsinh (env "c"*t)) (k:=n) (by omega)
      simp only [show m-1-1=m-2 by omega, hx, hx1, hn', roots]
      have Q0 := hroots t
      have Qsq := Real.sq_sqrt (positive t).le
      have Dsq := Real.sq_sqrt dpos.le
      generalize (env "f"*t)^(m-2) = P
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t))^(n-1) = U
      generalize (env "a"+env "b"*Real.arsinh (env "c"*t)) = V
      generalize Real.sqrt (env "d") = D at rd Dsq ⊢
      generalize Real.sqrt (1+env "c"^2*t^2) = Q at Qsq Q0 ⊢
      rw [g0]
      field_simp [rd, Q0, cne, dpos.ne', g4.2]
      grobner

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

/-- 7.1.4 #17: splitting into two integrals. -/
theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (ic : InverseFunctionDerivativeLaws I) (oc : StrictOrderLaws I)
    (ord : (∀ a, I.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, I.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0) :
    ReductionHoldsForAllExponents I P "x" rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.conditions
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.body rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.result
      rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb, hbc⟩, hbd, hbe⟩ := hF
  obtain ⟨he1, ho1, hi1, hl1, hn1, hn2⟩ := hcs
  subst he1
  have ho1n := oc.ne _ _ ho1
  have hl1 := ord.1 _ hl1
  have hbbn := ic.eventually_sqrt_radicand_defined_ne_zero (r := fun x => 1 + c ^ 2 * x ^ 2) hbb (fun x => by ring)
  have hbbr5 : ∀ᶠ x in 𝓝 t, I.rootDefined (1 + c ^ 2 * x ^ 2) 2 := hbbn.1
  have hbbs5 : ∀ᶠ x in 𝓝 t, ¬I.root (1 + c ^ 2 * x ^ 2) 2 = 0 ∨ P.powDefined
    (I.root (1 + c ^ 2 * x ^ 2) 2) (-1) :=
    hbbn.2.mono fun _ h => Or.inl h
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hbd2 := ic.root_sq _ hbd.self_of_nhds
  have hbeu0 := ic.radicand_ne_zero_of_root_ne_zero hbd.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds)
  have hbe0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbe.self_of_nhds
  have hbbr52 := ic.root_sq _ hbbr5.self_of_nhds
  have hbbs5u0 := ic.radicand_ne_zero_of_root_ne_zero hbbr5.self_of_nhds (K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds)
  have hbbs50 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hbbs5.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + b * I.fn UnaryOperation.arcsinh (c * x)) (n + (-1)) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd3 : ∀ᶠ x in 𝓝 t, P.powDefined (f * x) (m + (-2)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-2) h (by push_cast; ring)
  have hg1 : ¬(c ^ 2 * d) = 0 := by grind
  have hg2 : ¬c = 0 := by grind
  have hg3 : ¬c ^ 2 = 0 := by grind
  refine ⟨by tauto, fun Φ h1 h2 => ⟨by tauto, ?_⟩⟩
  refine (((((((K.hasDerivAt_comp_div (f := fun v => f * v) hd1.self_of_nhds
    ((hasDerivAt_id' t).const_mul _)).const_mul _).fun_mul
    (hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + b * I.fn UnaryOperation.arcsinh (c * v)) hbc.self_of_nhds
    (((hasDerivAt_fun_comp (f := fun v => c * v) (ic.hasDerivAt_arcsinh (r := 1 + c ^ 2 * t ^ 2) hbb.self_of_nhds
    (by ring)) ((hasDerivAt_id' t).const_mul _)).const_mul _).const_add _))).mul_const _).fun_add
    (((((hasDerivAt_fun_comp (f := fun v => 1 + c ^ 2 * v ^ 2) (ic.root _ hbbr5.self_of_nhds hbbs5u0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_mul
    ((hasDerivAt_fun_comp (f := fun v => d + c ^ 2 * d * v ^ 2) (ic.root _ hbd.self_of_nhds hbeu0)
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _)).fun_inv hbe0)).const_mul _).fun_mul
    h1).fun_neg)).fun_add ((h2.const_mul _).fun_neg)).congr_deriv ?_
  have hp1 : P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = P.pow
    (a + b * I.fn UnaryOperation.arcsinh (c * t)) n / (a + b * I.fn UnaryOperation.arcsinh (c * t)) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hbc0 n (n + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hbc0)).symm
  have hp2 : P.pow (f * t) (m + (-1)) = P.pow (f * t) m / (f * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  have hp3 : P.pow (f * t) (m + (-2)) = P.pow (f * t) m / (f * t) ^ 2 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-2)) 2 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2, hp3]
  clear hba hbb hbc hbd hbe hbbr5 hbbs5 hd1 hd2 hd3 h1 h2 hp1 hp2 hp3
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) (n + (-1)) = W1 at *
  generalize P.pow (a + b * I.fn UnaryOperation.arcsinh (c * t)) n = W2 at *
  generalize I.root (d + c ^ 2 * d * t ^ 2) 2 = z1 at *
  generalize I.root (1 + c ^ 2 * t ^ 2) 2 = z2 at *
  generalize P.pow (f * t) (m + (-1)) = W3 at *
  generalize P.pow (f * t) (m + (-2)) = W4 at *
  generalize I.fn UnaryOperation.arcsinh (c * t) = z3 at *
  generalize P.pow (f * t) m = W5 at *
  obtain ⟨kk, rfl⟩ : ∃ kk, z1 = kk * z2 := ⟨z1 * z2⁻¹, by field_simp⟩
  obtain rfl : d = kk ^ 2 :=
    mul_right_cancel₀ hbbs5u0 (by linear_combination -hbd2 + kk ^ 2 * hbbr52)
  have hkk : kk ≠ 0 := by
    rintro rfl
    simp at *
  field_simp
  obtain ⟨hff, htt⟩ := mul_ne_zero_iff.1 hba0
  simp only [hbbr52]
  field_simp
  grind

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .real :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real InverseFunctionDerivativeLaws.real StrictOrderLaws.real
    Toolkit.real_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsOffAllCuts .complex :=
  rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex InverseFunctionDerivativeLaws.complex
    StrictOrderLaws.complex Toolkit.complex_linear_ne_zero_of_one_lt_or_lt_neg_one

theorem rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_complex : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- `arsinh (c x)` has derivative `c / √(1 + c² x²)`. -/
theorem Section07_01_04.hasDerivAt_arsinh_const_mul (c t : ℝ) :
    HasDerivAt (fun w => Real.arsinh (c * w)) (c * (Real.sqrt (1 + c ^ 2 * t ^ 2))⁻¹) t := by
  have hA := (Real.hasDerivAt_arsinh (c * t)).comp t ((hasDerivAt_id' t).const_mul c)
  refine hA.congr_deriv ?_
  rw [mul_pow]
  ring

/-- `d + c² d x²` splits as `d (1 + c² x²)` under a power, for `d > 0` or an integer power. -/
theorem Section07_01_04.mul_rpow_one_add_mul_sq_of_pos_or_int {d c x p : ℝ} (h : 0 < d ∨ ∃ k : ℤ, p = k) :
    (d + c ^ 2 * d * x ^ 2) ^ p = d ^ p * (1 + c ^ 2 * x ^ 2) ^ p := by
  rcases h with h | ⟨k, rfl⟩
  · rw [show d + c ^ 2 * d * x ^ 2 = d * (1 + c ^ 2 * x ^ 2) by ring,
      Real.mul_rpow h.le (by positivity)]
  · exact Toolkit.mul_rpow_one_add_mul_sq_of_intCast k

theorem Section07_01_04.rpow_sub_half_eq_mul_inv_sqrt {u p : ℝ} (hu : 0 < u) : u ^ (p + -2⁻¹) = u ^ p * (√u)⁻¹ := by
  rw [Real.rpow_add hu, Real.sqrt_eq_rpow, Real.rpow_neg hu.le]
  norm_num

end

/-! Substitutions with a factor that is constant over ℝ -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_complex : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy_holds_real_integer_exponents : rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate) rfl [(.ne (.app2 .mul (.var "e") (.var "m")) (.int 0))]
    (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy, rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h1 := h (.int (.var "m")) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h2 := h (.gt (.var "m") (.int 1)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      have h3 := h (.ne (.var "e") (.int 0)) (by simp [rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopy])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi07_01_04Rule020XPowerTimesPowerOfLinearInArcsinhOverSqrtQuadraticBinomialReductionListCopyNondegenerate_holds_real_integer_exponents

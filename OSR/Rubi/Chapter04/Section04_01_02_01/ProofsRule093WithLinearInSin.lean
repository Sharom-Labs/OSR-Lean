module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Toolkit.Sine
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.IntegrationFindings
import OSR.LinearCombinationOfIntegrals
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules001To013OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules014To031OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules032To047OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules048To061OfTwoPowersOfLinearInSin
import OSR.Rubi.Chapter04.Section04_01_02_01.StatedRules062To102WithHalfPowersOfLinearInSin
import OSR.Toolkit.IntegerPowerSteps

@[expose] public section
noncomputable section

/-! # Rubi section 4.1.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings

def rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate : CalculusRule where
  id := "integration.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate"; legacyId := some "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.var "a") (.var "I1")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.var "I2")))
  integrals := [("I1", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.var "n")) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1))))),
    ("I2", (.app2 .mul (.pow (.app2 .mul (.var "d") (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))) (.app2 .add (.var "n") (.int 1))) (.pow (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.pow (.app1 .sin (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))) (.int 2)))) (.int (-1)))))]
  independent := ["a", "b", "d", "e", "f", "n"]
  conditions := [.ne (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0),
    .ne (.var "d") (.int 0),
    .or (.gt (.app2 .add (.pow (.var "a") (.int 2)) (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2)))) (.int 0)) (.eq (.var "a") (.int 0))]
  priority := 13111
  description := "RUBI 4.1.2.1 #90"
  provenance := _root_.OSR.Toolkit.provenanceFromIntegrationRulesAndRubi "rubi:4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n:90" "4 Trig functions/4.1 Sine/4.1.2.1 (a+b sin)^m (c+d sin)^n.m#90"

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- The added alternative makes the quadratic residual denominator locally
nonzero wherever the original reciprocal is defined. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents_second_proof : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  refine two_integral_expansion_holds_with_definedness (I := FieldInterpretation.real) rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.body
    (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[0]!).2 (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.integrals[1]!).2
    (.var "a") (.app2 .mul (.app2 .mul (.int (-1)) (.var "b"))
      (.pow (.var "d") (.int (-1)))) (by decide) (by decide) ?_
  intro env hcs t hF
  rcases hn : intValue? (env "n") with _ | n
  · have h := hF.self_of_nhds
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, FieldInterpretation.real, Defined, eval, hn] at h
  have en := (intValue?_eq_some_iff _ _).mp hn
  have i0 : intValue? (0 : ℝ) = some 0 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i1 : intValue? (1 : ℝ) = some 1 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have im1 : intValue? (-1 : ℝ) = some (-1) := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in0 : intValue? (n : ℝ) = some n := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have in1 : intValue? ((n : ℝ) + 1) = some (n + 1) :=
    (intValue?_eq_some_iff _ _).2 (by push_cast; ring)
  have guard0 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[0]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  have guard1 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[1]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  have guard2 := hcs (rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.conditions[2]!) (by simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate])
  norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Condition.Holds, Defined, eval, FieldInterpretation.real,
    en, i0, i1, i2, im1, in0, in1] at guard0 guard1 guard2
  have h0 := hF.self_of_nhds
  norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
    en, i0, i1, i2, im1, in0, in1] at h0
  rcases h0 with ⟨hpow, hden⟩
  have hd : env "d" ≠ 0 := guard1
  let S := Real.sin (env "e" + env "f" * t)
  have hquad : env "a" ^ 2 - env "b" ^ 2 * S ^ 2 ≠ 0 := by
    rcases guard2 with hpos | ha
    · have hs : S ^ 2 ≤ 1 := by
        exact Real.sin_sq_le_one _
      nlinarith
    · rw [ha]
      intro hz
      have hb : env "b" ≠ 0 := by
        intro hb
        apply guard0
        rw [ha, hb]
        norm_num
      have hS : S ≠ 0 := by
        intro hs
        apply hden
        dsimp only [S] at hs
        rw [ha, hs]
        ring
      have hmul : env "b" ^ 2 * S ^ 2 ≠ 0 :=
        mul_ne_zero (pow_ne_zero 2 hb) (pow_ne_zero 2 hS)
      apply hmul
      nlinarith [hz]
  have hquad_nhds : ∀ᶠ w in 𝓝 t,
      env "a" ^ 2 - env "b" ^ 2 * Real.sin (env "e" + env "f" * w) ^ 2 ≠ 0 := by
    let q : ℝ → ℝ := fun w => env "a" ^ 2 - env "b" ^ 2 *
      Real.sin (env "e" + env "f" * w) ^ 2
    have hcont : ContinuousAt q t := by
      dsimp [q]
      fun_prop
    exact hcont.eventually_ne (by simpa [q, S] using hquad)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · trivial
  · norm_num [Defined, eval, FieldInterpretation.real, im1, hd]
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · filter_upwards [hF, hquad_nhds] with w hw hq
    norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, Defined, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1] at hw ⊢
    grind
  · norm_num [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate, eval, FieldInterpretation.real,
      en, i0, i1, i2, im1, in0, in1]
    have hbase : env "d" * S ≠ 0 ∨ 0 ≤ n := by
      by_cases hn : n < 0
      · left
        exact mul_ne_zero hd (hpow hn).2
      · right
        omega
    have hshift : (env "d" * S) ^ (1 + n) =
        (env "d" * S) ^ n * (env "d" * S) ^ (1 : ℕ) := by
      exact (congrArg (fun k : ℤ => (env "d" * S) ^ k)
        (show 1 + n = n + (1 : ℕ) by omega)).trans
        (Toolkit.zpow_add_int (env "d" * S) n 1 hbase)
    change (env "d" * S) ^ n / (env "a" + env "b" * S) = _
    dsimp only [S] at hquad ⊢
    dsimp only [S] at hshift
    rw [show n + 1 = 1 + n by omega, hshift]
    have hden' : Real.sin (env "e" + env "f" * t) * env "b" + env "a" ≠ 0 := by
      intro hz
      apply hden
      linear_combination hz
    have hquad' : -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) +
        env "a" ^ 2 ≠ 0 := by
      intro hz
      apply hquad
      linear_combination hz
    have hinv : (Real.sin (env "e" + env "f" * t) * env "b" + env "a")⁻¹ =
        (env "a" - Real.sin (env "e" + env "f" * t) * env "b") *
          (-(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2)⁻¹ := by
      field_simp [hden', hquad']
      ring
    have hquadEq : env "a" ^ 2 +
        -(env "b" ^ 2 * Real.sin (env "e" + env "f" * t) ^ 2) =
        -(Real.sin (env "e" + env "f" * t) ^ 2 * env "b" ^ 2) + env "a" ^ 2 := by
      ring
    rw [hquadEq]
    simp only [div_eq_mul_inv]
    rw [show env "a" + env "b" * Real.sin (env "e" + env "f" * t) =
      Real.sin (env "e" + env "f" * t) * env "b" + env "a" by ring, hinv]
    field_simp [hd]
    ring

end

section
open OSR OSR.Toolkit

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.Holds .real := by
  show rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.Holds .real
  exact rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real_integer_exponents_second_proof

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem Section04_01_02_01.real_sq_sub_sq_mul_sin_sq_ne_zero (a b z : ℝ) (h : a + b * FieldInterpretation.real.sin z ≠ 0)
    (hab : FieldInterpretation.real.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) :
    ¬a ^ 2 + -(b ^ 2 * FieldInterpretation.real.sin z ^ 2) = 0 := by
  rcases hab with hab | rfl
  · have h1 : 0 < a ^ 2 + -b ^ 2 := hab
    have h2 : FieldInterpretation.real.sin z ^ 2 ≤ 1 := Real.sin_sq_le_one z
    nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.2 h2)]
  · intro h1
    exact h (by simpa using h1)

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi04_01_02_01Rule015SinPowerTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule050TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule027PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule016PowerOfLinearInSinTimesLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule017PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule023PowerOfLinearInSinTimesLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule025SinSquaredTimesPowerOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule056SinPowerTimesSquareOfLinearInSinExpansion
  _root_.OSR.Rubi.rubi04_01_02_01Rule057PowerOfLinearInSinTimesSquareOfLinearInSinReductionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule092TwoPowersOfLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule009TwoPowersOfLinearInSinClosedForm
  _root_.OSR.Rubi.rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopy
  _root_.OSR.Rubi.rubi04_01_02_01Rule028PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule058PowerOfLinearInSinTimesSquareOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule018PowerOfLinearInSinTimesLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule026SinSquaredTimesPowerOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule029TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule030TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule060TwoPowersOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule045PowerOfLinearInSinOverSqrtOfLinearInSinReduction
  _root_.OSR.Rubi.rubi04_01_02_01Rule046PowerOfLinearInSinOverSqrtOfLinearInSinReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 4.1.2.1 #90: splitting into two integrals. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (split : ∀ a b z, a + b * I.sin z ≠ 0 → (I.lt 0 (a ^ 2 + -b ^ 2) ∨ a = 0) →
      ¬a ^ 2 + -(b ^ 2 * I.sin z ^ 2) = 0) :
    ReductionHoldsForAllExponents I P "x" rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.conditions
      rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.body
      rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.result rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.integrals := by
  intro env hcs t hF
  simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "d" = d, env "e" = e, env "f" = f, env "n" = n at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨-, hd, hab⟩ := hcs
  obtain ⟨hb1, hb2⟩ := hF
  have hq : ∀ᶠ x in 𝓝 t, ¬a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2) = 0 :=
    hb2.mono fun x h => split _ _ _ (K.ne_zero_of_ne_zero_or_powDefined_neg_one h) hab
  have hb10 := K.ne_zero _ _ hb1.self_of_nhds
  have hb20 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hb2.self_of_nhds
  have hq0 := hq.self_of_nhds
  have hq1 := hq.mono fun x h => (Or.inl h : _ ∨
    P.powDefined (a ^ 2 + -(b ^ 2 * I.sin (e + f * x) ^ 2)) (-1))
  refine ⟨⟨⟨hb1, hq1⟩, hb1.mono fun x h => K.defined_add_one h, hq1⟩, fun Φ h1 h2 =>
    ⟨Or.inl hd, ?_⟩⟩
  refine ((h1.const_mul _).add (h2.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hb10]
  generalize P.pow (d * I.sin (e + f * t)) n = U
  generalize I.sin (e + f * t) = sn at *
  generalize hw : a ^ 2 + -(b ^ 2 * sn ^ 2) = w at *
  generalize hz : a + b * sn = z at *
  field_simp
  rw [← hw, ← hz]
  ring

theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_holds_real : rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  show rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.HoldsOffAllCuts .real
  exact rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Section04_01_02_01.real_sq_sub_sq_mul_sin_sq_ne_zero

/-- #90 fails over `ℂ`: at `a = 2`, `b = d = f = 1`, `n = 0` and `sin (e + f x) = 2` the integrand
  is `1/4`,
but the integrals divide by `a ^ 2 - b ^ 2 sin ^ 2 = 0`. -/
theorem rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate_not_holds_complex : ¬rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerate.HoldsForAllExponents .complex := OSR.Calculus.CalculusRule.HoldsForAllExponents.not_of_off_all_cuts (by decide) <| by
  show ¬rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.HoldsOffAllCuts .complex
  intro h
  obtain ⟨z, hz⟩ := Complex.sin_surjective 2
  let env : String → ℂ := fun s => if s = "a" then 2 else if s = "e" then z else
    if s = "n" then 0 else 1
  have hcs : ∀ c ∈ rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.conditions,
      ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex env c := by
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, PowerExtension.complex,
      FieldInterpretation.complex, env]
    norm_num
  have hs : ∀ᶠ v in 𝓝 (0 : ℂ), Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hb : ∀ᶠ v in 𝓝 (0 : ℂ), 2 + Complex.sin (z + v) ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simp [hz])
  have hF : ∀ᶠ v in 𝓝 (0 : ℂ), DefinedWithPowers FieldInterpretation.complex PowerExtension.complex
      (Function.update env "x" v) rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy.body := by
    simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
      Function.update]
    exact ⟨hs.mono fun _ h => Or.inr ⟨h, 0, by simp⟩, hb.mono fun _ h => Or.inr
      (Or.inr ⟨h, -1, by simp⟩)⟩
  have hI := ((h env hcs 0 hF).1 _ List.mem_cons_self).self_of_nhds
  simp [rubi04_01_02_01Rule093SinPowerOverLinearInSinExpansionListCopyNondegenerateCopy, DefinedWithPowers, evalWithPowers, PowerExtension.complex, FieldInterpretation.complex, env,
    Function.update, hz] at hI

end

end OSR.Rubi

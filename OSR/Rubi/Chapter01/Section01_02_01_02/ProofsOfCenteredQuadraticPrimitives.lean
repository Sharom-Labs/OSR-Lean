module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_02.StatedRules023To040WithPowersOfQuadratic
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutResult
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section
/-! # Homogeneous primitives at a centered quadratic root -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The logarithmic derivative of the centered quadratic is twice that of its affine factor,
without replacing a principal power by a product of separate powers. -/
private theorem centered_quadratic_rate {𝕜 : Type} [Field 𝕜]
    {a b c d e t : 𝕜} (he : e ≠ 0) (hroot : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (hcenter : b * e - 2 * c * d = 0) :
    (b + c * (2 * t)) * (d + e * t) = 2 * e * (a + b * t + c * t ^ 2) := by
  apply mul_left_cancel₀ he
  linear_combination -2 * hroot - (d + e * t) * hcenter

private theorem centered_product_rate {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e m p t : 𝕜} (he : e ≠ 0) (hroot : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (hcenter : b * e - 2 * c * d = 0)
    (hm : P.powDefined (d + e * t) m) (hp : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) p)
      ((m + 2 * p) * e * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) / (d + e * t)) t := by
  have hl : HasDerivAt (fun v : 𝕜 => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  have hq : HasDerivAt (fun v : 𝕜 => a + b * v + c * v ^ 2) (b + c * (2 * t)) t := by
    simpa using ((((hasDerivAt_id' t).const_mul b).const_add a).fun_add (((hasDerivAt_id' t).pow 2).const_mul c))
  have hl' := K.hasDerivAt_comp_div (f := fun v : 𝕜 => d + e * v) hm hl
  have hq' := K.hasDerivAt_comp_div (f := fun v : 𝕜 => a + b * v + c * v ^ 2) hp hq
  refine (hl'.mul hq').congr_deriv ?_
  have hn := K.ne_zero _ _ hm
  have hN := K.ne_zero _ _ hp
  have hrate := centered_quadratic_rate (t := t) he hroot hcenter
  have hdiv : (b + c * (2 * t)) / (a + b * t + c * t ^ 2) = 2 * e / (d + e * t) :=
    (div_eq_div_iff hN hn).2 hrate
  simp only [mul_div_assoc, hdiv]
  ring

/-- The release order is `m + 2p = -2`, so the centered primitive is
`-(d+e*x)/e` times the unchanged source. -/
def rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot : CalculusRule :=
  {rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm with
    id := rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm.id ++ "AtCenteredRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:27"
    result := .app2 .mul (.app2 .mul (.app2 .mul (.int (-1))
      (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.var "e") (.int (-1))))
      rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm.body
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 2)) (.int 0),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)] }

private theorem centered_rule027 {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot.conditions
      rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot.body rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot.result := by
  intro env hc t hF
  simp only [rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot, rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    K.pow_two, K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or, neg_one_mul] at hc hF ⊢
  have e0 := hc.2.2.1
  refine ⟨hF.mono fun v hv => ⟨Or.inr (K.defined_neg_one e0), hv⟩, ?_⟩
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let m := env "m"
  let p := env "p"
  have hc0 : c * d ^ 2 - b * d * e + a * e ^ 2 = 0 := by linear_combination hc.1.2
  have hc1 : b * e - 2 * c * d = 0 := by linear_combination hc.2.2.2.2.2.2.2.1
  have ho : m + 2 * p = -2 := by linear_combination hc.2.1
  obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
  have hd := centered_product_rate K e0 hc0 hc1 hm hp
  have hL : HasDerivAt (fun v : 𝕜 => -(d + e * v) * e⁻¹) (-e * e⁻¹) t := by
    simpa using (((((hasDerivAt_id' t).const_mul e).const_add d).neg).mul_const e⁻¹)
  apply (hL.mul hd).congr_deriv
  have hn := K.ne_zero _ _ hm
  change (-e * e⁻¹) * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) +
    (-(d + e * t) * e⁻¹) * ((m + 2 * p) * e * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) / (d + e * t)) = _
  rw [ho]
  generalize P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p = u
  have he : e ≠ 0 := e0
  change d + e * t ≠ 0 at hn
  generalize d + e * t = w at hn ⊢
  field_simp
  ring

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot_holds_real :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| centered_rule027 PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot_holds_complex :
    rubi01_02_01_02Rule027LinearPowerTimesQuadraticPowerClosedFormAtCenteredRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| centered_rule027 PowerDerivativeLaws.complex

private theorem centered_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e m p t : 𝕜} (he : e ≠ 0) (hroot : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (hcenter : b * e - 2 * c * d = 0) (horder : m + 2 * p + 1 ≠ 0)
    (hm : P.powDefined (d + e * t) m) (hp : P.powDefined (a + b * t + c * t ^ 2) p) :
    HasDerivAt (fun v => (d + e * v) * (e * (m + 2 * p + 1))⁻¹ *
        (P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) p))
      (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) t := by
  have hf := centered_product_rate K he hroot hcenter hm hp
  have hl : HasDerivAt (fun v : 𝕜 => (d + e * v) * (e * (m + 2 * p + 1))⁻¹)
      (e * (e * (m + 2 * p + 1))⁻¹) t := by
    simpa using (((hasDerivAt_id' t).const_mul e).const_add d).mul_const (e * (m + 2 * p + 1))⁻¹
  apply (hl.mul hf).congr_deriv
  have hn := K.ne_zero _ _ hm
  change (e * (e * (m + 2 * p + 1))⁻¹) * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) +
    ((d + e * t) * (e * (m + 2 * p + 1))⁻¹) *
      ((m + 2 * p) * e * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) / (d + e * t)) = _
  generalize P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p = u
  generalize d + e * t = w at hn ⊢
  generalize m + 2 * p = j at horder ⊢
  field_simp
  ring

/-- The centered source is homogeneous, so this chart can discard the printed recurrence. -/
def rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot : CalculusRule :=
  {rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction.id ++ "AtCenteredRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:36"
    shape := .antideriv
    integrals := []
    result := .app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1))))
      rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction.body
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int (-1)) (.var "p"),
      .gt (.var "m") (.int 0),
      .gt (.int 1) (.var "m"),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "m") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0)] }

private theorem centered_rule036 {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (horder : ∀ m : 𝕜, I.lt 0 m → I.lt m 1 → ∀ k : ℤ, m + k + 1 ≠ 0) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.conditions
      rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.body rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.result := by
  intro env hc t hF
  simp only [rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot, rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    K.pow_two, K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or, neg_one_mul] at hc hF ⊢
  obtain ⟨k, hk⟩ := hc.2.2.2.2.1
  have hs : env "m" + 2 * env "p" + 1 ≠ 0 := by
    rw [(I.toInt?_eq _ _).1 hk]
    exact horder _ hc.2.2.1 hc.2.2.2.1 k
  have he := hc.2.2.2.2.2.1
  have hroot : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hc.1.2
  have hcenter : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by
    linear_combination hc.2.2.2.2.2.2.2.2.2.1
  refine ⟨hF.mono fun v hv => ⟨Or.inr (K.defined_neg_one (mul_ne_zero he hs)), hv⟩, ?_⟩
  obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
  exact centered_primitive K he hroot hcenter hs hm hp

/-- The centered source is homogeneous, so this chart can discard the printed recurrence. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot : CalculusRule :=
  {rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.id ++ "AtCenteredRoot"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:39"
    shape := .antideriv
    integrals := []
    result := .app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.pow (.app2 .mul (.var "e") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1))) (.int (-1))))
      rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.body
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
      .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

private theorem centered_rule039 {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.conditions
      rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.body rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.result := by
  intro env hc t hF
  simp only [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    K.pow_two, K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or, neg_one_mul] at hc hF ⊢
  have hs := hc.2.2.2.2.2.2.2.2.2.1
  have he := hc.2.2.2.2.1
  have hroot : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hc.1.2
  have hcenter : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by
    linear_combination hc.2.2.2.2.2.2.2.2.1
  refine ⟨hF.mono fun v hv => ⟨Or.inr (K.defined_neg_one (mul_ne_zero he hs)), hv⟩, ?_⟩
  obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
  exact centered_primitive K he hroot hcenter hs hm hp

private theorem shifted_integer_ne_between_zero_and_one {m : ℝ} (hm : 0 < m) (hM : m < 1)
    (k : ℤ) : m + k + 1 ≠ 0 := by
  intro h
  have hk : (-2 : ℝ) < k := by linarith
  have hk' : (k : ℝ) < -1 := by linarith
  exact (by omega : ¬ ((-2 : ℤ) < k ∧ k < -1)) ⟨by exact_mod_cast hk, by exact_mod_cast hk'⟩

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot_holds_real :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| centered_rule036 PowerDerivativeLaws.real (fun _ => shifted_integer_ne_between_zero_and_one)

theorem rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot_holds_complex :
    rubi01_02_01_02Rule036LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| centered_rule036 PowerDerivativeLaws.complex (by
    intro m hm hM k h
    have hRe := congrArg Complex.re h
    simp only [Complex.add_re, Complex.intCast_re, Complex.one_re, Complex.zero_re] at hRe
    exact shifted_integer_ne_between_zero_and_one hm.2.2 hM.2.2 k hRe)

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot_holds_real :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| centered_rule039 PowerDerivativeLaws.real

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot_holds_complex :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredRoot.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| centered_rule039 PowerDerivativeLaws.complex

private theorem centered_log_primitive {𝕜 : Type} [NontriviallyNormedField 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {a b c d e m p t : 𝕜} {log : 𝕜 → 𝕜}
    (he : e ≠ 0) (hroot : c * d ^ 2 - b * d * e + a * e ^ 2 = 0)
    (hcenter : b * e - 2 * c * d = 0) (horder : m + 2 * p + 1 = 0)
    (hm : P.powDefined (d + e * t) m) (hp : P.powDefined (a + b * t + c * t ^ 2) p)
    (hg : HasDerivAt log (d + e * t)⁻¹ (d + e * t)) :
    HasDerivAt (fun v => (d + e * v) * e⁻¹ *
        (P.pow (d + e * v) m * P.pow (a + b * v + c * v ^ 2) p) * log (d + e * v))
      (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) t := by
  have hf := centered_product_rate K he hroot hcenter hm hp
  have hl : HasDerivAt (fun v : 𝕜 => d + e * v) e t := by
    simpa using ((hasDerivAt_id' t).const_mul e).const_add d
  apply (((hl.mul_const e⁻¹).mul hf).mul (hg.comp t hl)).congr_deriv
  have hn := K.ne_zero _ _ hm
  change (e * e⁻¹ * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) +
    (d + e * t) * e⁻¹ * ((m + 2 * p) * e *
      (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p) / (d + e * t))) * log (d + e * t) +
    ((d + e * t) * e⁻¹ * (P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p)) * ((d + e * t)⁻¹ * e) = _
  generalize P.pow (d + e * t) m * P.pow (a + b * t + c * t ^ 2) p = u
  generalize d + e * t = w at hn ⊢
  have hJ : m + 2 * p = -1 := eq_neg_of_add_eq_zero_left horder
  rw [hJ]
  field_simp
  ring

/-- At total degree `-1`, keep the original powers in the locally constant coefficient of
`log |d+e*x|`. This covers both components of the real source. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder : CalculusRule :=
  {rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.id ++ "AtCenteredLogOrder"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:39"
    shape := .antideriv
    integrals := []
    result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.pow (.var "e") (.int (-1)))) rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.body)
      (.app1 .ln (.app1 .abs (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))))
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder_holds_real :
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder.HoldsForAllExponents .real := .of_off_all_cuts_real <| by
  change AntiderivativeHoldsForAllExponents FieldInterpretation.real PowerExtension.real "x"
    rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder.conditions rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder.body rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder.result
  let K := PowerDerivativeLaws.real
  intro env hc t hF
  simp only [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
    Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
    K.pow_two, K.pow_neg_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
    one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
    false_and, false_or, neg_one_mul, FieldInterpretation.real] at hc hF ⊢
  have he := hc.2.2.2.2.1
  have hroot : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
    linear_combination hc.1.2
  have hcenter : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by
    linear_combination hc.2.2.2.2.2.2.2.2.1
  have hs := hc.2.2.2.2.2.2.2.2.2.1
  refine ⟨hF.mono fun v hv => ⟨⟨Or.inr (K.defined_neg_one he), hv⟩,
    abs_pos.2 (K.ne_zero _ _ hv.1)⟩, ?_⟩
  obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
  simp only [Real.log_abs]
  exact centered_log_primitive K he hroot hcenter hs hm hp (Real.hasDerivAt_log (K.ne_zero _ _ hm))

/-- The complex primitive is local on the ordinary cut chart of the affine logarithm. -/
def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart : CalculusRule :=
  {rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction with
    id := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.id ++ "AtCenteredLogOrderOnComplexLogChart"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.2 (d+e x)^m (a+b x+c x^2)^p.m:39"
    shape := .antideriv
    integrals := []
    offCutComplex := [(.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))]
    result := .app2 .mul (.app2 .mul (.app2 .mul (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))
      (.pow (.var "e") (.int (-1)))) rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction.body)
      (.app1 .ln (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))))
    conditions := [.eq (.app2 .add (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.var "d")) (.var "e"))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
      .gt (.int 0) (.var "m"),
      .ne (.app2 .add (.app2 .add (.var "m") (.var "p")) (.int 1)) (.int 0),
      .int (.app2 .mul (.int 2) (.var "p")),
      .ne (.var "e") (.int 0),
      .ne (.var "b") (.int 0),
      .ne (.var "c") (.int 0),
      .ne (.var "p") (.int 0),
      .eq (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-2)) (.var "c")) (.var "d"))) (.int 0),
      .eq (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0)] }

def rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart.heads : List HeadSemantics := []

theorem rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart.heads rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_result (r := rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart) (hs := []) (by decide) (by simp [AllHeadsHaveMeaning]) ?_ ?_
  · intro E _
    refine branchCutsAreThin_cons_of_deriv branchCutsAreThin_nil fun env hc t hF => ?_
    simp only [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder,
      rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, List.not_mem_nil] at hc hF ⊢
    read_rule at hc ⊢
    refine ⟨fun _ => env "e", hF.mono fun v _ => ⟨?_, hc.2.2.2.2.1⟩⟩
    simpa using ((hasDerivAt_id' v).const_mul (env "e")).const_add (env "d")
  · intro E _ env hc t hF hcut
    let K := PowerDerivativeLaws.complex
    have hTwo (z : ℂ) : (powerAwayFromLogCut E).pow z 2 = z ^ 2 := K.pow_two z
    have hInv (z : ℂ) : (powerAwayFromLogCut E).pow z (-1) = z⁻¹ := K.pow_neg_one z
    simp only [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder, rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.forall_mem_cons, List.not_mem_nil,
      Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
      Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
      Function.update_of_ne (by decide : "d" ≠ "x"), Function.update_of_ne (by decide : "e" ≠ "x"),
      Function.update_of_ne (by decide : "m" ≠ "x"), Function.update_of_ne (by decide : "p" ≠ "x"),
      hTwo, hInv, Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero,
      one_mul, true_and, and_true, Expr.closed, Expr.varList, List.isEmpty_cons, Bool.false_eq_true,
      false_and, false_or, neg_one_mul, complexAwayFromLogCut, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      Complex.ofReal_zero] at hc hF ⊢
    simp only [rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrderOnComplexLogChart,
      rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReductionAtCenteredLogOrder,
      rubi01_02_01_02Rule039LinearPowerTimesQuadraticPowerReduction, List.mem_singleton, forall_eq,
      evalWithPowers, Function.update_self, Function.update_of_ne (by decide : "d" ≠ "x"),
      Function.update_of_ne (by decide : "e" ≠ "x")] at hcut
    have he := hc.2.2.2.2.1
    have hroot : env "c" * env "d" ^ 2 - env "b" * env "d" * env "e" + env "a" * env "e" ^ 2 = 0 := by
      linear_combination hc.1.2
    have hcenter : env "b" * env "e" - 2 * env "c" * env "d" = 0 := by
      linear_combination hc.2.2.2.2.2.2.2.2.1
    have hs := hc.2.2.2.2.2.2.2.2.2.1
    refine ⟨hF.and hcut |>.mono fun _ hv => ⟨⟨Or.inr (K.defined_neg_one he), hv.1⟩, hv.2⟩, ?_⟩
    obtain ⟨hm, _, hp⟩ := hF.self_of_nhds
    exact centered_log_primitive K he hroot hcenter hs hm hp
      ((IsLogarithmOn.complex_away_from_log_cut E).deriv _ hcut.self_of_nhds)

end OSR.Rubi

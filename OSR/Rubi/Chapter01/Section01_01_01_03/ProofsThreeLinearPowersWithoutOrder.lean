module

public import OSR.Rubi.Chapter01.Section01_01_01_03.ProofsRules064To065AndVersion4_16Rules056To057OfThreeLinearPowersInClosedFormPart2
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.Hypergeometric2F1Complex
import OSR.Toolkit.Hypergeometric2F1Real
import OSR.Toolkit.ThreeAffineHypergeometric

@[expose] public section
noncomputable section

/-! # Hypergeometric primitives for three linear powers without an order on the integer exponent. -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- The real chart works for every integer `n`, not just positive ones. -/
def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder : CalculusRule := { rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate with
  id := "integration.rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder"
  conditions := rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate.conditions.take 2 ++ rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate.conditions.drop 9 }

/-- The inherited hypergeometric head. -/
noncomputable def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder.heads : List HeadSemantics := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads

/-- RUBI release 1.1.1.3 #64 for `(d e - c f)/(b c - a d) ≥ 0`, over ℝ. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => ?_⟩
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder.heads, rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder, rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_neg_one_real]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "m" =
      m, env "n" = n, env "p" = p at *
  casesm* _ ∧ _
  have hm : ∀ k : ℤ, m ≠ k := by assumption
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, n = k := by assumption
  have hD : b * c + -(a * d) ≠ 0 := by assumption
  have hΔ : b * e + -(a * f) ≠ 0 := by assumption
  have hs : 0 ≤ (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ := by
    have h1 : 0 < (d * e + -(c * f)) * (b * c + -(a * d))⁻¹ ∨ d * e + -(c * f) = 0 ∨
      b * c + -(a * d) = 0 := by assumption
    rcases h1 with h | h | h
    · exact h.le
    · rw [h, zero_mul]
    · exact absurd h hD
  have hm1 : m + 1 ≠ 0 := fun h => hm (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (m + 1) := not_isNonpositiveInteger_of_not_int fun k h => hm (k - 1) (by push_cast; linarith)
  obtain rfl : p = -(m + 1) - 1 - k := by linarith
  have hA : ∀ᶠ v in 𝓝 t, 0 < a + b * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (a + b * v) m).mono fun v h => pos_of_pow_defined h hm
  have hE1 : ∀ᶠ v in 𝓝 t, 0 < e + f * v := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (e + f * v) (-(m + 1) - 1 - k)).mono fun v h =>
        pos_of_pow_defined h (fun j h => hm (-j - 2 - k) (by push_cast; linarith))
  have hC : ∀ᶠ v in 𝓝 t, c + d * v ≠ 0 := (by assumption : ∀ᶠ v in 𝓝 t,
    (PowerExtension.realWithHeads E).powDefined (c + d * v) k).mono fun v h => K.ne_zero _ _ h
  generalize eD : b * c + -(a * d) = D at *
  generalize eΔ : b * e + -(a * f) = Δ at *
  have d1 : (PowerExtension.realWithHeads E).powDefined D k := K.int_defined _ _ hD
  have d2 : (PowerExtension.realWithHeads E).powDefined Δ (k + 1) := by
    exact_mod_cast K.int_defined Δ (k + 1) hΔ
  have e1 : Δ ^ ((k : ℝ) + 1) = Δ ^ k * Δ := by rw [Real.rpow_add_one hΔ, Real.rpow_intCast]
  have d3 : Δ ^ ((k : ℝ) + 1) ≠ 0 := by rw [e1]; exact mul_ne_zero (zpow_ne_zero _ hΔ) hΔ
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v ∧
      0 < e + f * v ∧
      0 < (e + f * v) ^ (m + 1) ∧
      (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹) < 1 := by
    filter_upwards [hA, hE1] with v h1 h2
    refine ⟨h1, h2, Real.rpow_pos_of_pos h2 _, ?_⟩
    have h3 : 0 ≤ (d * e + -(c * f)) * D⁻¹ * ((a + b * v) * (e + f * v)⁻¹) := by positivity
    linarith
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (m + 1) (-(k : ℝ)) (m + 2) ((c * f + -(d *
      e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹))) := by
    filter_upwards [h] with v hv
    exact (hypergeometric2F1Domain_of_lt_one hb (by ring) hv.2.2.2).symm
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dY : HasDerivAt (fun v => (a + b * v) ^ (m + 1) * ((e + f * v) ^ (m + 1))⁻¹) ((m + 1) * (Δ *
      ((a + b * t) ^ m * ((e + f * t) ^ (m + 1))⁻¹ * (e + f * t)⁻¹))) t := by
    refine ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_mul
      ((hasDerivAt_rpow (m + 1) hasDerivAt_const_add_mul_real (by assumption)).fun_inv (ne_of_gt (by
          assumption)))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
    generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
    generalize eA : a + b * t = A at *
    generalize eE : e + f * t = L at *
    field_simp
    subst eΔ eA eE; ring
  have dZ : HasDerivAt (fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) ((c * f +
      -(d * e)) * D⁻¹ * (Δ / (e + f * t) ^ 2)) t := by
    refine ((hasDerivAt_const_add_mul_real.const_mul _).fun_mul ((hasDerivAt_const_add_mul_real.fun_inv (ne_of_gt (by
        assumption))).mul_const _)).congr_deriv ?_
    field_simp
    subst eΔ; ring
  have main := hasDerivAt_mul_hypergeometric2F1_comp_symm (p := (k : ℝ)) (c := m + 2) (t := t)
    (z := fun v => (c * f + -(d * e)) * (a + b * v) * ((e + f * v)⁻¹ * D⁻¹)) hb (by ring) hzt dY dZ
        (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t))]
      generalize (a + b * t) ^ m = X, (e + f * t) ^ (m + 1) = Y at *
      generalize eE : e + f * t = L at *
      field_simp)
  refine ((main.const_mul (D ^ k * ((Δ ^ k * Δ)⁻¹ * (m + 1)⁻¹))).congr_of_eventuallyEq (h.mono fun v
      hv => ?_)).congr_deriv ?_
  · dsimp only
    rw [e1, Real.rpow_intCast]
    ring
  · have hCt := hC.self_of_nhds
    rw [show 1 - (c * f + -(d * e)) * (a + b * t) * ((e + f * t)⁻¹ * D⁻¹) =
      Δ * (c + d * t) * ((e + f * t)⁻¹ * D⁻¹) by
        generalize eE : e + f * t = L at *
        field_simp
        subst eD eΔ eE; ring,
      Real.rpow_sub (by assumption), Real.rpow_sub_one (ne_of_gt (by assumption)),
      Real.rpow_neg (le_of_lt (by assumption))]
    simp only [Real.rpow_intCast, mul_zpow, inv_zpow]
    have z1 := zpow_ne_zero k hD
    have z2 := zpow_ne_zero k hΔ
    have z3 := zpow_ne_zero k (ne_of_gt (by assumption : 0 < e + f * t))
    generalize D ^ k = X₁, Δ ^ k = X₂, (e + f * t) ^ k = X₃ at *
    field_simp

/-- At `x = 0`, the three bases are `1, 2, 3` and the integer exponent is zero. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder_instance :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "n" then 0 else if k = "m" then -1/2 else if k = "p" then -3/2 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder.body := by
  norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder, rubi01_01_01_03Rule064ThreeLinearPowersClosedFormNondegenerate, AllConditionsHold, ConditionHolds, TermIsDefined,
    exprValue, Expr.closed, Function.update, FieldInterpretation.real, PowerExtension.real, intValue?_eq_some_iff]
  refine ⟨⟨0, by simp⟩, ?_⟩
  intro k h
  have h' : (-1 : ℝ) = 2 * k := by linarith
  have : (-1 : ℤ) = 2 * k := by exact_mod_cast h'
  omega

/-- The 4.16 formula with the same condition range as its release counterpart. -/
def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder : CalculusRule := { rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate with
  id := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedForm.id ++ "WithoutOrder"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:56"
  conditions := [.eq (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.var "p")) (.int 2)) (.int 0),
    .int (.var "n"),
    .nint (.var "m"),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "f")))) (.int 0),
    .ge (.app2 .mul (.app2 .add (.app2 .mul (.var "d") (.var "e")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "c") (.var "f")))) (.pow (.app2 .add (.app2 .mul (.var "b") (.var "c")) (.app2 .mul (.int (-1)) (.app2 .mul (.var "a") (.var "d")))) (.int (-1)))) (.int 0)] }

/-- The original 4.16 hypergeometric head. -/
def rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormNondegenerate.heads

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder_holds_real :
    rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder.heads .real :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder_holds_real

theorem rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder_instance_real :
    let env : String → ℝ := fun k => if k = "x" ∨ k = "n" then 0 else if k = "m" then -1/2 else if k = "p" then -3/2 else if k = "c" then 2 else if k = "e" then 3 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder.conditions ∧ TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule056ThreeLinearPowersClosedFormWithoutOrder.body :=
  rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrder_instance

/-- In the complex chart, the integer exponent can also have either sign or be zero. -/
def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex : CalculusRule := { rubi01_01_01_03Rule064ThreeLinearPowersClosedForm with
  id := "integration.rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex"
  conditions := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.conditions.take 2 ++
    [threeAffineParameter, .ne threeAffineD (.int 0), .ne threeAffineDelta (.int 0)]
  offCutComplex := [threeAffineHypergeometricCut] }

/-- The inherited hypergeometric head. -/
noncomputable def rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.heads : List HeadSemantics := rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads

private theorem eventually_const_add_mem_slitPlane {a : ℂ} (ha : a ∈ Complex.slitPlane) :
    ∀ᶠ x in 𝓝 (0 : ℂ), a + x ∈ Complex.slitPlane := by
  have h : ContinuousAt (fun x : ℂ => a + x) 0 := by fun_prop
  exact h (Complex.isOpen_slitPlane.mem_nhds (by simpa using ha))

private def distinctAffineSample (n p : ℂ) (s : String) : ℂ :=
  if s = "m" then -1/2 else if s = "c" then 2 else if s = "n" then n else if s = "p" then p else if s = "e" then 3 else 1

private theorem three_affine_parameter_regular {E : HeadInterpretation ℂ} {env : String → ℂ}
    (hm : ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) env threeAffineParameter) : ¬IsNonpositiveInteger (env "m" + 1) := by
  simp [threeAffineParameter, ConditionHoldsWithPowers,
    DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff] at hm
  refine not_isNonpositiveInteger_iff.mpr fun k h => ?_
  rcases hm with hn | hp
  · exact hn (-(k : ℤ) - 1) (by push_cast; linear_combination h)
  · have hre := congrArg Complex.re h
    simp at hre
    rcases hp with hp | hp
    · linarith [hp.2, k.cast_nonneg (α := ℝ)]
    · rw [hp] at hre
      simp at hre
      linarith [k.cast_nonneg (α := ℝ)]

private theorem frequently_three_affine_off_cut {E : HeadInterpretation ℂ} {env : String → ℂ} {t : ℂ}
    (hD : env "b" * env "c" - env "a" * env "d" ≠ 0)
    (hΔ : env "b" * env "e" - env "a" * env "f" ≠ 0)
    (hF : ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x) rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body) :
    ∃ᶠ y in 𝓝 t, ∀ᶠ x in 𝓝 y, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" x)
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body [threeAffineHypergeometricCut]) := by
  have K := PowerDerivativeLaws.complexWithHeads E
  have hsource := hF
  simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers] at hF
  have nearL := hF.2.mono fun _ h => K.ne_zero _ _ h
  have hf := frequently_one_sub_three_affine_hypergeometric_argument_mem_slitPlane hD hΔ nearL.self_of_nhds
  refine (hf.and_eventually ((eventually_eventually_nhds.2 hsource).and (eventually_eventually_nhds.2 nearL))).mono fun s hs => ?_
  obtain ⟨hs, hsF, hsL⟩ := hs
  have hB (v : ℂ) (hv : env "e" + env "f" * v ≠ 0) :=
    one_sub_three_affine_hypergeometric_argument (x := v) hD hv
  rw [hB s hsL.self_of_nhds] at hs
  have hcont : ContinuousAt (fun x : ℂ => (env "b" * env "e" - env "a" * env "f") * (env "c" + env "d" * x) /
    ((env "b" * env "c" - env "a" * env "d") * (env "e" + env "f" * x))) s := by
    apply ContinuousAt.div (by fun_prop) (by fun_prop)
    exact mul_ne_zero hD hsL.self_of_nhds
  have nearB := hcont (Complex.isOpen_slitPlane.mem_nhds hs)
  filter_upwards [hsF, hsL, nearB] with v hvF hvL hvB
  rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
  refine ⟨hvF, fun w hw => ?_⟩
  simp only [List.mem_singleton] at hw
  subst w
  simp [threeAffineHypergeometricCut,
    threeAffineD, threeAffineDelta, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, hD, hvL, hvB]

  exact hvB

theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.heads rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex .complex := .of_off_all_cuts (by decide) <| by
  have guard {E : HeadInterpretation ℂ} {env : String → ℂ}
      (hc : ∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.conditions, ConditionHoldsWithPowers
        (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) :
      env "b" * env "c" - env "a" * env "d" ≠ 0 ∧ env "b" * env "e" - env "a" * env "f" ≠ 0 ∧
        ¬IsNonpositiveInteger (env "m" + 1) := by
    have hD := hc _ (List.mem_of_getElem? (i := 3) rfl)
    have hΔ := hc _ (List.mem_of_getElem? (i := 4) rfl)
    have hm : ConditionHoldsWithPowers _ _ _ threeAffineParameter := hc _ (List.mem_of_getElem? (i := 2) rfl)
    simp [threeAffineD, threeAffineDelta, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hD hΔ
    exact ⟨hD, hΔ, three_affine_parameter_regular hm⟩
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_⟩⟩
  · intro env hc t hF
    obtain ⟨hD, hΔ, -⟩ := guard hc
    exact frequently_three_affine_off_cut hD hΔ hF
  · intro env hc t hF
    have K := PowerDerivativeLaws.complexWithHeads E
    have H := Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.heads, rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.heads]) hE
    have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] = hypergeometric2F1 a b c z := H.head
    have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
      Hypergeometric2F1Domain (fun z => 1 - z ∈ Complex.slitPlane) a b c z := H.dom
    obtain ⟨hD, hΔ, hm⟩ := guard hc
    have hn := hc _ (List.mem_of_getElem? (i := 1) rfl)
    simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff] at hn
    obtain ⟨k, hk⟩ := hn
    have hmp : env "m" + env "n" + env "p" + 2 = 0 := by
      have h := hc _ (List.mem_of_getElem? (i := 0) rfl)
      simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
        FieldInterpretation.withHeadInterpretation] using h
    change _ ∧ HasDerivAt _ (evalWithPowers _ _ _ (undefinedOnBranchCutsOf _ _)) _
    rw [evalWithPowers_undefinedOnBranchCutsOf]
    change ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update env "x" v)
      (undefinedOnBranchCutsOf rubi01_01_01_03Rule064ThreeLinearPowersClosedForm.body [threeAffineHypergeometricCut]) at hF
    simp only [definedWithPowers_undefinedOnBranchCutsOf_complex, List.mem_singleton, forall_eq] at hF
    have hsrc := hF.mono fun _ h => h.1
    have hcut := hF.mono fun _ h => h.2.2
    simp [rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, evalWithPowers] at hsrc
    simp [threeAffineHypergeometricCut, threeAffineD, threeAffineDelta, evalWithPowers] at hcut
    simp [CalculusRule.awayFromBranchCuts, rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, DefinedWithPowers, DefinedArgumentsWithPowers,
      evalWithPowers, evalArgumentsWithPowers, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hv, hd, Complex.cpow_neg, Complex.cpow_one,
      ← sub_eq_add_neg]
    clear hF
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
      env "m" = m, env "n" = n, env "p" = p at *
    have hm0 : m + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hm 0
    have nearL := hsrc.2.mono fun _ h => K.ne_zero _ _ h
    have hB (x : ℂ) (hx : e + f * x ≠ 0) := one_sub_three_affine_hypergeometric_argument (x := x) hD hx
    have hcutZ : ∀ᶠ x in 𝓝 t, 1 - (c * f - d * e) * (a + b * x) /
        ((b * c - a * d) * (e + f * x)) ∈ Complex.slitPlane := (hcut.and nearL).mono fun x hx => by rw [hB x hx.2]; exact hx.1
    have hA := hsrc.1.1.mono fun _ h => K.defined_of_eq_add_int 1 h (by simp : m + 1 = _)
    have hden : ∀ᶠ x in 𝓝 t, ∃ k : ℤ, intValue? (-1 : ℂ) = some k ∧
        (k < 0 → b * c - a * d ≠ 0 ∧ e + f * x ≠ 0) :=
      nearL.mono fun x hx => ⟨-1, (intValue?_eq_some_iff _ _).mpr (by norm_num), fun _ => ⟨hD, hx⟩⟩
    have hp : m + 1 = -p + ((-(k + 1) : ℤ) : ℂ) := by push_cast; linear_combination hmp - hk
    have hL' : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined (e + f * x) (m + 1) :=      hsrc.2.mono fun x h => by
        apply K.defined_of_eq_add_int (u := e + f * x) (-(k + 1)) _ hp
        change e + f * x ∈ Complex.slitPlane ∨ e + f * x ≠ 0 ∧ ∃ j : ℤ, -p = j
        rcases h with h | ⟨h, j, hj⟩
        · exact .inl h
        · exact .inr ⟨h, -j, by simp [hj]⟩
    have hn1 : n + 1 = ((k + 1 : ℤ) : ℂ) := by push_cast; rw [hk]
    constructor
    · refine ⟨⟨⟨.inr ⟨hD, k, hk⟩, hA⟩, ⟨⟨.inr ⟨hΔ, k + 1, hn1⟩, hL'⟩, ?_⟩⟩,
          hden.mono (fun _ h => Or.inl h), ?_⟩
      · exact nearL.mono fun x hx => .inl ⟨-1, (intValue?_eq_some_iff _ _).mpr (by norm_num),
          fun _ => ⟨⟨hm0, fun h => (hΔ h).elim⟩, fun h => (hx h).elim⟩⟩
      · exact hcutZ.mono fun x hx => .inr ⟨by ring, hm, .inl (by
          simpa only [div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹] using hx)⟩
    · have main := hasDerivAt_three_affine_normalized_hypergeometric2F1 hmp hm hD hsrc.1.1.self_of_nhds
        hsrc.1.2.self_of_nhds hsrc.2.self_of_nhds hcutZ.self_of_nhds
      have dm := main.mul_const (((m + 1) * (b * e - a * f))⁻¹)
      refine (dm.congr_of_eventuallyEq ((nearL.and hsrc.1.2).mono fun x hx => ?_)).congr_deriv ?_
      · dsimp only
        have hC := K.ne_zero _ _ hx.2
        rw [hB x hx.1]
        have eqL : p + 1 = ((-(k : ℤ)) : ℂ) - (m + 1) := by
          linear_combination hmp - hk
        rw [eqL, Complex.cpow_sub _ _ hx.1, hn1, hk, ← Int.cast_neg]
        simp only [Complex.cpow_intCast, div_zpow, mul_zpow, zpow_neg, inv_div, inv_zpow,
          div_eq_mul_inv, mul_inv, mul_comm (b * c - a * d)⁻¹]
        rw [zpow_add_one₀ hΔ]
        simp only [inv_inv, mul_inv]
        have hc0 := zpow_ne_zero k hC
        have hl0 := zpow_ne_zero k hx.1
        generalize (c + d * x) ^ k = CP at *
        generalize (e + f * x) ^ k = LP at *
        field_simp [hc0, hl0]
      · field_simp

/-- A point in the proved chart, with three positive bases and `1-z = 4/3`. -/
theorem rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex_applies_complex (E : HeadInterpretation ℂ) :
    ∃ env : String → ℂ, (∀ c ∈ rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env c) ∧
      ∀ᶠ x in 𝓝 (0 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) (Function.update env "x" x)
        (undefinedOnBranchCutsOf rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.body rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex.offCutComplex) := by
  refine ⟨distinctAffineSample 0 (-3/2), ?_, ?_⟩
  · norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineParameter, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, intValue?_eq_some_iff]
    intro j hj
    have hh := congrArg Complex.re hj
    have hh' : (-1 : ℝ) = 2 * j := by norm_num at hh; linarith
    have : (-1 : ℤ) = 2 * j := by exact_mod_cast hh'
    omega
  · have h1 : (1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h2 : (2 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have h3 : (3 : ℂ) ∈ Complex.slitPlane := Or.inl (by simp)
    have hf : ContinuousAt (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 := by
      apply ContinuousAt.div (by fun_prop) (by fun_prop)
      norm_num
    have ht : (fun x : ℂ => 2 * (2 + x) / (3 + x)) 0 ∈ Complex.slitPlane := Or.inl (by norm_num [Complex.div_re])
    have near := hf (Complex.isOpen_slitPlane.mem_nhds ht)
    filter_upwards [eventually_const_add_mem_slitPlane h1, eventually_const_add_mem_slitPlane h2,
      eventually_const_add_mem_slitPlane h3, near] with x hx1 hx2 hx3 hx4
    have hx30 := Complex.slitPlane_ne_zero hx3
    change 2 * (2 + x) / (3 + x) ∈ Complex.slitPlane at hx4
    rw [definedWithPowers_undefinedOnBranchCutsOf_complex]
    norm_num [rubi01_01_01_03Rule064ThreeLinearPowersClosedFormWithoutOrderComplex,
      rubi01_01_01_03Rule064ThreeLinearPowersClosedForm, distinctAffineSample, threeAffineD, threeAffineDelta,
      threeAffineHypergeometricCut, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
      FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, hx1, hx2, hx3, hx30, hx4]


end OSR.Rubi

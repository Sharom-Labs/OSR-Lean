module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_01.StatedRule024AndUnreleasedRule019
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.BinomialClosedFormsOffCut
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.Hypergeometric2F1Real

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.1.1: proofs (core v2 layout, docs/core-v2.md)

`∫ (a + b x + c x^2)^p dx` on the real interval between the roots,
with its decreasing affine limit: with `q^2 = b^2 - 4 a c`, `1 - z` is
`(q - b - 2 c x)/(2 q)`. -/

namespace OSR.Rubi

section

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

/-- Noninteger orders use the quadratic's positive interval, including its decreasing affine limit. -/
def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder : CalculusRule := { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:19"
  conditions := [.nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .or (.gt (.int 0) (.var "c")) (.gt (.int 0) (.var "b"))] }

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads : List HeadSemantics := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads

/-- Noninteger orders use the quadratic's positive interval, including its decreasing affine limit. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder : CalculusRule := { rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder"
  legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p.m:24"
  conditions := [.nint (.var "p"),
    .ge (.int 0) (.var "c"),
    .or (.gt (.int 0) (.var "c")) (.gt (.int 0) (.var "b"))] }

noncomputable def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate.heads

private theorem quadratic_gauss_at_point (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads)
    (env : String → ℝ) (t : ℝ)
    (hF : ∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.body)
    (chart : (∀ᶠ v in 𝓝 t, (PowerExtension.realWithHeads E).powDefined
        (env "a" + env "b" * v + env "c" * v ^ 2) (env "p")) →
      (∀ k : ℤ, env "p" ≠ k) ∧ 4 * env "a" * env "c" < env "b" ^ 2 ∧
      ∀ᶠ v in 𝓝 t, 0 < √(env "b" ^ 2 + -(4 * env "a" * env "c")) + -env "b" + -(2 * env "c" * v)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.result) ∧
    HasDerivAt (fun v => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" v) rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.result)
      (evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" t) rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.body) t := by
  have K := PowerDerivativeLaws.realWithHeads E
  have H := Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads]) hE
  have hv : ∀ a b c z, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] =
    realHypergeometric2F1 a b c z := H.head
  have hd : ∀ a b c z, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, z] ↔
    Hypergeometric2F1Domain (· < 1) a b c z := H.dom
  simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, hv, hd,
      K.pow_two,
    K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff, pow_realWithHeads,
    intValue?_two_real, intValue?_neg_one_real]
    at hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hab, hL⟩ := chart hF
  have hn1 : p + 1 ≠ 0 := fun h => hp (-1) (by push_cast; linarith)
  have hb : ¬IsNonpositiveInteger (p + 1) := not_isNonpositiveInteger_of_not_int fun k h => hp (k - 1) (by push_cast; linarith)
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hF.mono fun _ hv => pos_of_pow_defined hv hp
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hprod : ∀ v : ℝ,
      (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) = -(4 * c) * (a + b * v + c * v ^ 2) :=
    fun v => by linear_combination hq
  have h : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 ∧
      0 < q + -b + -(2 * c * v) ∧
      0 < (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) ∧
      (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹) = 1 - (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹) := by
    filter_upwards [hC, hL] with v h1 hL
    refine ⟨h1, hL, by positivity, ?_⟩
    field_simp
    ring
  have h' : ∀ᶠ v in 𝓝 t, (Hypergeometric2F1Domain (· < 1) (-p) (p + 1) (p + 2) ((b + q + 2 * c * v)
      * (q⁻¹ * 2⁻¹))) := by
    filter_upwards [h] with v hv
    have hv1 := hv.2.2.1
    have hv2 := hv.2.2.2
    exact hypergeometric2F1Domain_of_lt_one hb (by ring) (by rw [hv2]; linarith)
  have h'' := h.and h'
  refine ⟨by hyp_dom h'', ?_⟩
  have ht := h.self_of_nhds
  have hBt := ht.2.2.1
  have hzt := ht.2.2.2
  casesm* _ ∧ _
  have dB : HasDerivAt (fun v => (q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) (-(2 * c) * (q⁻¹ * 2⁻¹)) t
      := by
    exact (((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b)).mul_const _
        |>.congr_deriv (by ring)
  have dY : HasDerivAt (fun v => (a + b * v + c * v ^ 2) ^ (p + 1) * (2 * q * (q + -b + -(2 * c *
      v))⁻¹)) ((p + 1) * (-q * (a + b * t + c * t ^ 2) ^ p) + p * ((-(2 * c) * (q⁻¹ * 2⁻¹)) / ((q +
      -b + -(2 * c * t)) * (q⁻¹ * 2⁻¹))) * ((a + b * t + c * t ^ 2) ^ (p + 1) * (2 * q * (q + -b +
      -(2 * c * t))⁻¹))) t := by
    refine ((hasDerivAt_rpow (p + 1) hasDerivAt_quadratic_real (by assumption)).fun_mul
      ((((((hasDerivAt_id' t).const_mul (2 * c)).fun_neg.const_add (q + -b))).fun_inv (ne_of_gt (by
          assumption))).const_mul (2 * q))).congr_deriv ?_
    rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
    generalize (a + b * t + c * t ^ 2) ^ p = Y
    generalize eL : q + -b + -(2 * c * t) = L at *
    generalize eM : b + q + 2 * c * t = M at *
    field_simp
    subst eL eM
    linear_combination (p + 1) * Y * hprod t
  have main := hasDerivAt_mul_base_power_mul_hypergeometric2F1 (p := p) (c := p + 2) (z := fun v => (b + q + 2 * c * v) * (q⁻¹ * 2⁻¹))
      hb (by ring)
    (h.mono fun v hv => hv.2.2.2) hBt dB dY (by
      rw [Real.rpow_add_one (ne_of_gt (by assumption : 0 < a + b * t + c * t ^ 2))]
      generalize (a + b * t + c * t ^ 2) ^ p = Y
      generalize eL : q + -b + -(2 * c * t) = L at *
      generalize eM : b + q + 2 * c * t = M at *
      field_simp
      subst eL eM
      linear_combination Y * hq)
  refine ((main.const_mul (-((p + 1)⁻¹ * q⁻¹))).congr_of_eventuallyEq (h.mono fun v hv =>
      ?_)).congr_deriv ?_
  · have hv1 := hv.2.2.1
    dsimp only
    rw [Real.rpow_add_one hv1.ne']
    have hv2 := hv.2.1
    generalize ((q + -b + -(2 * c * v)) * (q⁻¹ * 2⁻¹)) ^ p = X
    generalize realHypergeometric2F1 _ _ _ _ = Z
    field_simp
  · field_simp

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder .real := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE env hcs t hF => quadratic_gauss_at_point E hE env t hF ?_⟩
  intro hSource
  simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, intValue?_eq_some_iff] at hcs
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨hp, hcle, hbneg⟩ := hcs
  have hs : c < 0 ∨ (c = 0 ∧ b < 0) := by
    rcases hcle with h | h
    · exact .inl h
    · exact .inr ⟨h.symm, hbneg.resolve_left (by linarith)⟩
  have hC : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 := hSource.mono fun _ hv => pos_of_pow_defined hv hp
  have hab : 4 * a * c < b ^ 2 := by
    have h := hC.self_of_nhds
    rcases hs with hc | ⟨rfl, hb⟩
    · nlinarith [mul_neg_of_pos_of_neg h hc, sq_nonneg (b + 2 * c * t)]
    · nlinarith [mul_pos_of_neg_of_neg hb hb]
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hq : √(b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := Real.sq_sqrt (by linarith)
  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  have hprod : ∀ v : ℝ,
      (q + -b + -(2 * c * v)) * (b + q + 2 * c * v) = -(4 * c) * (a + b * v + c * v ^ 2) :=
    fun v => by linear_combination hq
  refine ⟨hp, hab, ?_⟩
  filter_upwards [hC] with v h1
  rcases hs with hc | ⟨rfl, hb⟩
  · have h2 := mul_pos (by linarith : 0 < -(4 * c)) h1
    rw [← hprod] at h2
    by_contra h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (by linarith))) h2
  · linarith

/-- The release formula is the same primitive on this real domain. -/
theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder.heads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateAtNonintegerOrder .real :=
  rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateAtNonintegerOrder_holds_real

def quadraticGaussDiscriminant : Expr :=
  .app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 4) (.var "a")) (.var "c")))

/-- The sign of this numerator is the sign of `1 - z` on the positive-discriminant chart. -/
def quadraticGaussLeftBase : Expr :=
  .app2 .add (.app2 .add (.app2 .root quadraticGaussDiscriminant (.int 2)) (.app2 .mul (.int (-1)) (.var "b")))
    (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "x")))

/-- The Gauss primitive on the left exterior component of a convex quadratic. -/
def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart : CalculusRule := { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart"
  offCutReal := [quadraticGaussLeftBase]
  conditions := [.nint (.var "p"), .gt (.var "c") (.int 0), .gt quadraticGaussDiscriminant (.int 0)] }

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.heads : List HeadSemantics := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate.heads

/-- The release form on the same left exterior component. -/
def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart : CalculusRule := { rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate with
  id := "integration.rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart"
  offCutReal := [quadraticGaussLeftBase]
  conditions := [.nint (.var "p"), .gt (.var "c") (.int 0), .gt quadraticGaussDiscriminant (.int 0)] }

noncomputable def rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.heads : List HeadSemantics := rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerate.heads

private theorem quadratic_gauss_exterior_leaves_a_point (E : HeadInterpretation ℝ) :
    BranchCutsLeaveAPoint (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.conditions rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.body rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.offCutReal := by
  intro env hcs _
  have K := PowerDerivativeLaws.realWithHeads E
  simp only [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart, definedWithPowers_undefinedOnBranchCutsOf_real]
  simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate, quadraticGaussDiscriminant,
    quadraticGaussLeftBase, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, K.pow_two, intValue?_two_real] at hcs ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨-, hc, hΔ⟩ := hcs
  have hq0 : 0 < √(b ^ 2 + -(4 * a * c)) := Real.sqrt_pos.2 (by linarith)
  have hΔ' : 0 ≤ b ^ 2 + -(4 * a * c) := by linarith
  have hq := Real.sq_sqrt hΔ'

  generalize √(b ^ 2 + -(4 * a * c)) = q at *
  let t := (-b - q - 2) / (2 * c)
  have ht : b + 2 * c * t = -q - 2 := by dsimp [t]; field_simp; ring
  have hQ : 0 < a + b * t + c * t ^ 2 := by
    apply pos_of_mul_pos_left (b := 4 * c) _ (by positivity : 0 ≤ 4 * c)
    have he : 4 * c * (a + b * t + c * t ^ 2) = (b + 2 * c * t) ^ 2 - q ^ 2 := by linear_combination hq
    rw [mul_comm, he, ht]
    nlinarith
  have hQ' : ∀ᶠ v in 𝓝 t, 0 < a + b * v + c * v ^ 2 :=
    (show ContinuousAt (fun v : ℝ => a + b * v + c * v ^ 2) t by fun_prop).preimage_mem_nhds (Ioi_mem_nhds hQ)
  have hLeft : 0 < q + -b + -(2 * c * t) := by linarith
  have hLeft' : ∀ᶠ v in 𝓝 t, 0 < q + -b + -(2 * c * v) :=
    (show ContinuousAt (fun v : ℝ => q + -b + -(2 * c * v)) t by fun_prop).preimage_mem_nhds (Ioi_mem_nhds hLeft)
  exact ⟨t, hQ'.mono (fun _ h => .inl h), hΔ.le, hLeft'.mono (fun _ hv => by linarith)⟩

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart_holds_real :
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.heads .real := .of_off_all_cuts_real <|
  holdsOffAllCutsWithHeads_real_off_cut_of_point rfl rfl (by simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart])
    hypergeometric2F1_allHeadsHaveMeaning_real quadratic_gauss_exterior_leaves_a_point
    fun E hE env hcs t hF ho => quadratic_gauss_at_point E hE env t hF (by
      intro _
      have K := PowerDerivativeLaws.realWithHeads E
      simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart, quadraticGaussDiscriminant, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
        intValue?_eq_some_iff, K.pow_two, intValue?_two_real] at hcs
      have hL := ho.mono fun _ hv => (hv quadraticGaussLeftBase (by simp [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart])).2
      simp [quadraticGaussLeftBase, quadraticGaussDiscriminant, evalWithPowers,
        FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, K.pow_two,
        rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart,
        rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerate] at hL
      exact ⟨hcs.1, hcs.2.2, hL.mono (fun _ hv => by linarith)⟩)

theorem rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart_holds_real :
    rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.HoldsForAllExponentsWithHeads rubi01_02_01_01Rule024QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart.heads .real :=
  rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormNondegenerateOnLeftExteriorChart_holds_real

end
end OSR.Rubi

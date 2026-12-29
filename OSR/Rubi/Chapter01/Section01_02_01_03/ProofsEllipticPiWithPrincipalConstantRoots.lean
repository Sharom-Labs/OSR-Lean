module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRule099
import OSR.Toolkit.EllipticPiQuartic
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPrincipalKernelCharts
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticPiLinear
import OSR.Toolkit.EllipticRoot

@[expose] public noncomputable section

/-! # Elliptic Pi with principal constant roots for a general quadratic -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

/-- Keep only the scalar divisors and use the principal constant roots. -/
def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots : CalculusRule := { rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm with
  id := "integration.rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:161"
  conditions := [.ne (.var "e") (.int 0),
    .ne (.var "g") (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "g")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.int 2)) (.int 0),
    .ne (.app2 .root (.app2 .add (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "e")) (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))))) (.int 2)) (.int 0),
    .ne (.app2 .add (.app2 .mul (.app2 .add (.var "b") (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2))) (.var "f")) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "a")) (.var "g"))) (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0)] }

def rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.heads : List HeadSemantics := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm.heads

private theorem principalDerivative (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.heads) :
    ({ rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots with offCutComplex := [] } : CalculusRule).HoldsOnDomain
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex ["x"])
      (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex)
      (undefinedOnBranchCutsOf rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.body rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.offCutComplex) := by
  intro env hcs t hDomain
  have hn : ¬ ∃ k : ℤ, (2 : ℂ)⁻¹ = k := fun ⟨k, hk⟩ => one_half_ne_int (𝕜 := ℂ) k (by simpa [one_div] using hk)
  have hi : intValue? ((2 : ℂ)⁻¹) = none := by
    cases h : intValue? ((2 : ℂ)⁻¹) with
    | none => rfl
    | some k => exact (hn ⟨k, (intValue?_eq_some_iff _ _).1 h⟩).elim
  have hv : ∀ n φ m, E.head ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] = _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).1
  have hd : ∀ n φ m, E.headDefined ⟨"rubi1", "EllipticPi"⟩ [n, φ, m] ↔ _ :=
    fun n φ m => (ReadsPi.complex hE n φ m).2
  simp [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots,
    rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complexWithHeads, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, intValue?_neg_one_complex, undefinedOnBranchCutsOf, div_eq_mul_inv, Complex.cpow_neg_one,
    Function.update, hn, hi] at hcs hDomain ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  have hs2 : ComplexFunctions.sqrt (b ^ 2 + -(4 * a * c)) ^ 2 = b ^ 2 + -(4 * a * c) := by simp [ComplexFunctions.sqrt]
  generalize ComplexFunctions.sqrt (b ^ 2 + -(4 * a * c)) = s at *
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  obtain ⟨e0, g0, c0, R0, u2, u4, T0, D0⟩ := hcs
  have P0 : 2 * c * d + -(e * (b + s)) ≠ 0 := fun h => u4 ((complex_sqrt_eq_zero _).2 h)
  have Q0 : 2 * c * f + -(g * (b + s)) ≠ 0 := fun h => u2 ((complex_sqrt_eq_zero _).2 h)
  have T1 : b * f + s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have hF := hDomain.1.1.1.1
  have lin : ∀ α β : ℂ, β ≠ 0 → (∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane ∨ α + β * v = 0) →
      ∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane := fun α β h0 h => h.eventually_nhds.mono fun s hs =>
    (linear_hasNonzeroDerivativeNear h0).mem_slitPlane_of_sqrt_defined (.of_forall fun v => by fun_prop) hs
  have hL := lin d e e0 hF.1
  have hf := lin f g g0 hF.2.1.1
  have hS : ∀ᶠ v in 𝓝 t, a + b * v + c * v ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.2, hF.2.2] with v l1 l2
    apply mem_slitPlane_of_sqrt_ne_zero l1
    intro hz
    rcases l2 with h | h | h
    · exact h.2 hz
    · exact Complex.slitPlane_ne_zero h (by rw [hz, mul_zero])
    · exact h.1.2 hz
  have half : ∀ᶠ v in 𝓝 t, 2 * a * c * (b + s)⁻¹ + c * v ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt (b + -s + 2 * c * v) = ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (2 * a * c * (b + s)⁻¹ + c * v) := by
    filter_upwards [hDomain.2] with v l1
    have R0' : (b + s) ≠ 0 := R0
    simpa using mem_slitPlane_and_sqrt_of_pos_mul (r := 2) (u := 2 * a * c * (b + s)⁻¹ + c * v) two_pos (by
      push_cast; field_simp; linear_combination -hs2) l1
  have lin2 : ∀ᶠ v in 𝓝 t, -(e * f + -(d * g)) * (g * (d + e * v))⁻¹ ∈ Complex.slitPlane :=
    hDomain.1.1.1.2.2.mono fun v hv => by convert hv using 1; simp only [mul_inv]; ring
  have cut3 : ∀ᶠ v in 𝓝 t, (e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹) ∈
      Complex.slitPlane :=
    hDomain.1.1.2.2.mono fun v hv => by convert hv using 1; ring
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_sqrt_linear_ratio_quadratic_complex (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g)
    (R := (b + s)) (S := fun v => a + b * v + c * v ^ 2) (n := e * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * g⁻¹))
    (m := (b * d + s * d + -(2 * a * e)) * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))
    (M₁ := fun v => (e * f + -(d * g)) * ((b + s) + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * (b + s)))⁻¹))
    (M₂ := fun v => (e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))
    (by linear_combination -hs2) rfl rfl (by ring) rfl (fun v => by ring) c0 g0 P0 Q0 D0 T1 rfl (by ring)
    (fun v => rfl) (fun v => rfl) (by
      filter_upwards [hL, hf, hS, hDomain.1.2.2, cut3, lin2] with v l1 l2 l3 l4 l5 l6
      exact ⟨l1, l2, l3, l4, l5, l6⟩)
  refine ⟨?_, g3.congr_of_eventuallyEq (half.mono fun v hv => ?_)⟩
  · have L0 : ∀ᶠ v in 𝓝 t, d + e * v ≠ 0 := hL.mono fun v hv => Complex.slitPlane_ne_zero hv
    repeat' apply And.intro
    all_goals first
      | exact R0
      | exact g0
      | exact P0
      | exact T1
      | exact g1
      | exact g2
      | exact hF.1
      | exact hF.2.1.1
      | exact hF.2.1.2
      | exact hDomain.2.mono fun v hv => .inl hv
      | exact hDomain.1.2.2.mono fun v hv => .inl hv
      | exact cut3.mono fun v hv => .inl hv
      | exact half.mono fun v hv => .inl hv.1
      | exact L0.mono fun v hv => .inl ⟨Q0, hv⟩
      | exact L0.mono fun v hv => .inl ⟨T1, hv⟩
      | exact hL.mono fun v hv => .inl ⟨u2, complex_sqrt_ne_zero hv⟩
      | exact hS.and half |>.mono fun v hv => .inl ⟨⟨⟨g0, u4⟩, complex_sqrt_ne_zero hv.2.1⟩, complex_sqrt_ne_zero hv.1⟩
  · dsimp only
    rw [hv.2]
    have h2 := sq 2
    have h3 := complex_sqrt_ne_zero hv.1
    generalize ComplexFunctions.sqrt (2 * a * c * (b + s)⁻¹ + c * v) = y at *
    have h4 : ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt 2 * y) * y⁻¹ = 2 := by
      rw [show ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt 2 * y) * y⁻¹ = ComplexFunctions.sqrt 2 ^ 2 * (y * y⁻¹) by ring, h2, mul_inv_cancel₀ h3, mul_one]
    rw [mul_inv]
    linear_combination (ComplexFunctions.sqrt (2 * c * f + -(g * (b + s))) * (d + e * v) *
      ComplexFunctions.sqrt ((e * f + -(d * g)) * ((b + s) + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * (b + s)))⁻¹)) *
      ComplexFunctions.sqrt ((e * f + -(d * g)) * (2 * a + (b + s) * v) * ((d + e * v)⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹)) *
      ((ComplexFunctions.sqrt (a + b * v + c * v ^ 2))⁻¹ * ((ComplexFunctions.sqrt (2 * c * d + -(e * (b + s))))⁻¹ * g⁻¹)) *
      Heads.complexEllipticPi (e * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * g⁻¹))
        (ComplexFunctions.arcsin (ComplexFunctions.sqrt (2 * c * d + -(e * (b + s))) * ComplexFunctions.sqrt (f + g * v) *
          ((ComplexFunctions.sqrt (d + e * v))⁻¹ * (ComplexFunctions.sqrt (2 * c * f + -(g * (b + s))))⁻¹)))
        ((b * d + s * d + -(2 * a * e)) * (2 * c * f + -(g * (b + s))) * ((2 * c * d + -(e * (b + s)))⁻¹ * (b * f + s * f + -(2 * a * g))⁻¹))) * h4

private theorem principalCuts (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.conditions,
      ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c)
    (t : ℂ) (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.body) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) (undefinedOnBranchCutsOf rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.body rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.offCutComplex) := by
  have h := frequently_on_kernel_chart
    (es := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.offCutComplex)
    (A := fun e v => HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) e)
    (f := fun e v => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update env "x" v) e)
  apply (h ?_ t |>.and_eventually hF.eventually_nhds).mono
  · rintro s ⟨h1, h2⟩
    filter_upwards [h1, h2] with v h1 h2 using hasValueOffCuts_undefinedOnBranchCutsOf h2 h1
  clear h hF t
  intro t
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, PrincipalDomain.complex, Expr.variesWith, Expr.varList, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, K.pow_two, intValue?_two_complex] at hcs
  generalize ha : env "a" = a, hb : env "b" = b, hc : env "c" = c, hd' : env "d" = d, he' : env "e" = e, hf : env "f" = f, hg : env "g" = g at *
  generalize hsq : ComplexFunctions.sqrt (b ^ 2 + -(4 * a * c)) = s at *
  obtain ⟨e0, g0, c0, R0, u2, u4, T0, D0⟩ := hcs
  have P0 : 2 * c * d + -(e * (b + s)) ≠ 0 := fun h => u4 ((complex_sqrt_eq_zero _).2 h)
  have Q0 : 2 * c * f + -(g * (b + s)) ≠ 0 := fun h => u2 ((complex_sqrt_eq_zero _).2 h)
  have T1 : b * f + s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have hl : ∀ᶠ u in 𝓝[≠] t, d + e * u ≠ 0 := by
    have : Differentiable ℂ fun v : ℂ => d + e * v := by fun_prop
    by_cases h0 : d + e * t = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu h1
      exact hu (mul_left_cancel₀ e0 (by linear_combination h1 - h0))
    · exact (this.continuous.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl] with u hu w hw
  have hu' : ∀ᶠ v in 𝓝 u, d + e * v ≠ 0 :=
    (show Continuous fun v : ℂ => d + e * v by fun_prop).continuousAt.eventually_ne hu
  simp only [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots, rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> refine ⟨hu'.mono fun v hv => ?_, ?_⟩
  all_goals try
    simp [HasValueOffCuts, evalWithPowers, PowerExtension.complexWithHeads,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex, Function.update,
      ha, hb, hc, hd', he', hf, hg, hsq, T0, T1, Q0, g0, hv]
  · refine .inl ((linear_hasNonzeroDerivativeNear (α := b + -s) (β := 2 * c) (mul_ne_zero two_ne_zero c0)).congr fun v => ?_)
    simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
  · refine (linear_ratio_varies_or_mem_slitPlane (A := (e * f + -(d * g)) * (b + s) * (2 * c * f + -(g * (b + s)))⁻¹)
      (B := (e * f + -(d * g)) * (2 * c) * (2 * c * f + -(g * (b + s)))⁻¹) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 P0) (inv_ne_zero Q0))
      linear_combination h0
    · simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linear_ratio_varies_or_mem_slitPlane (A := (e * f + -(d * g)) * (2 * a) * (b * f + s * f + -(2 * a * g))⁻¹)
      (B := (e * f + -(d * g)) * (b + s) * (b * f + s * f + -(2 * a * g))⁻¹) rfl (fun h0 => .of_forall fun v => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · have h1 : (b + s) * d + -(2 * a * e) = 0 := by
        refine (mul_eq_zero.1 (?_ : ((e * f + -(d * g)) * (b * f + s * f + -(2 * a * g))⁻¹) * ((b + s) * d + -(2 * a * e)) = 0)).resolve_left
          (mul_ne_zero D0 (inv_ne_zero T1))
        linear_combination h0
      linear_combination -(f + g * v) * (b * f + s * f + -(2 * a * g))⁻¹ * h1 + (d + e * v) * mul_inv_cancel₀ T1
    · simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linear_ratio_varies_or_mem_slitPlane (A := -(e * f + -(d * g)) * g⁻¹) (B := 0) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 e0) (inv_ne_zero g0))
      linear_combination h0
    · simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_two, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hb, hc, hd', he', hf, hg, hsq]
      ring


theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots_holds_complex :
    rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots.heads .complex := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_, principalDerivative E hE⟩⟩
  · intro _ env hc t hF
    exact principalCuts E env hc t hF
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)

/-- The source and four kernel cuts admit the witness with discriminant `-4`. -/
theorem rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots_instance_complex :
    let env : String → ℂ := fun k => if k = "g" then -1 else if k = "b" then 0 else 1
    let r := rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 0) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  have hhalf : ¬ ∃ k : ℤ, (2 : ℂ)⁻¹ = k := fun ⟨k, hk⟩ => one_half_ne_int (𝕜 := ℂ) k (by simpa [one_div] using hk)
  have hnone : intValue? ((2 : ℂ)⁻¹) = none := by
    cases h : intValue? ((2 : ℂ)⁻¹) with
    | none => rfl
    | some k => exact (hhalf ⟨k, (intValue?_eq_some_iff _ _).1 h⟩).elim
  norm_num [rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedFormWithPrincipalConstantRoots,
    rubi01_02_01_03Rule099SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, undefinedOnBranchCutsOf, evalWithPowers, Expr.variesWith,
    Expr.varList, Expr.closed, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_two, intValue?_two_complex, intValue?_neg_one_complex,
    Complex.mem_slitPlane_iff, Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, complex_sqrt_eq_zero, complex_sqrt_one,
    complex_sqrt_neg_four, div_eq_mul_inv, hhalf, hnone]
  constructor <;> intro hr hi
  · have h := (complex_sqrt_eq_zero (2 + 2 * Complex.I)).1 (Complex.ext (by simp [hr]) (by simp [hi]))
    have hr' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hr'
  · have h := (complex_sqrt_eq_zero (2 + -(2 * Complex.I))).1 (Complex.ext (by simp [hr]) (by simp [hi]))
    have hr' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hr'

end OSR.Rubi

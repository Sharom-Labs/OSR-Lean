module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRule094
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticPiFactor
import OSR.Toolkit.EllipticPiLinear
import OSR.Toolkit.EllipticRoot

@[expose] public noncomputable section

/-! # Elliptic Π on the principal discriminant chart

The constant square root `s=√(-4ac)` may be imaginary. The substitution
and all the derivative cancellations use only `s²=-4ac` and the nonzero
written divisors. The cuts of the four varying kernel expressions must
still be excluded.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option maxHeartbeats 1100000
set_option maxRecDepth 4000

/-- Read the constant discriminant and the two nonzero constant prefactor roots at their principal values. -/
def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant : CalculusRule := { rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm with
  id := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.id ++ "WithPrincipalDiscriminant"
  legacyId := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.legacyId
  conditions := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.conditions }

def rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.heads : List HeadSemantics := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm.heads

private theorem principal_derivative (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.heads) :
    ({ rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant with offCutComplex := [] } : CalculusRule).HoldsOnDomain
      (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (HasValueOffCuts _ (PowerExtension.complexWithHeads E) .complex ["x"])
      (ConditionHoldsWithPrincipalValues _ (PowerExtension.complexWithHeads E) .complex)
      (undefinedOnBranchCutsOf rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.body rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.offCutComplex) := by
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
  simp [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant,
    rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPrincipalValues, HasValueOffCuts, ArgumentsHaveValuesOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, PowerExtension.complexWithHeads, evalWithPowers, evalArgumentsWithPowers, hv, hd,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, intValue?_two_complex, intValue?_neg_one_complex, undefinedOnBranchCutsOf, div_eq_mul_inv, Complex.cpow_neg_one,
    Function.update, hn, hi] at hcs hDomain ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g at *
  have hs2 : ComplexFunctions.sqrt (-(4 * a * c)) ^ 2 = -(4 * a * c) := by simp [ComplexFunctions.sqrt]
  generalize ComplexFunctions.sqrt (-(4 * a * c)) = s at *
  have sq : ∀ u : ℂ, ComplexFunctions.sqrt u ^ 2 = u := fun u => by simp [ComplexFunctions.sqrt]
  obtain ⟨e0, g0, a0, c0, u2, u4, T0, D0⟩ := hcs
  have hF := hDomain.1.1.1.1
  have R0 : s ≠ 0 := fun h => mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) a0) c0 (by rw [h] at hs2; linear_combination hs2)
  have P0 : 2 * c * d + -(e * s) ≠ 0 := fun h => u4 ((complex_sqrt_eq_zero _).2 h)
  have Q0 : 2 * c * f + -(g * s) ≠ 0 := fun h => u2 ((complex_sqrt_eq_zero _).2 h)
  have T1 : s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have lin : ∀ α β : ℂ, β ≠ 0 → (∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane ∨ α + β * v = 0) →
      ∀ᶠ v in 𝓝 t, α + β * v ∈ Complex.slitPlane := fun α β h0 h => h.eventually_nhds.mono fun s hs =>
    (linear_hasNonzeroDerivativeNear h0).mem_slitPlane_of_sqrt_defined (.of_forall fun v => by fun_prop) hs
  have hL := lin d e e0 hF.1
  have hf := lin f g g0 hF.2.1.1
  have hS : ∀ᶠ v in 𝓝 t, a + c * v ^ 2 ∈ Complex.slitPlane := by
    filter_upwards [hF.2.1.2, hF.2.2] with v l1 l2
    apply mem_slitPlane_of_sqrt_ne_zero l1
    intro hz
    rcases l2 with h | h | h
    · exact h.2 hz
    · exact Complex.slitPlane_ne_zero h (by rw [hz, mul_zero])
    · exact h.1.2 hz
  have half : ∀ᶠ v in 𝓝 t, 2 * a * c * s⁻¹ + c * v ∈ Complex.slitPlane ∧
      ComplexFunctions.sqrt (-s + 2 * c * v) = ComplexFunctions.sqrt 2 * ComplexFunctions.sqrt (2 * a * c * s⁻¹ + c * v) := by
    filter_upwards [hDomain.2] with v l1
    have R0' : s ≠ 0 := R0
    simpa using mem_slitPlane_and_sqrt_of_pos_mul (r := 2) (u := 2 * a * c * s⁻¹ + c * v) two_pos (by
      push_cast; field_simp; linear_combination -hs2) l1
  have hLast : ∀ᶠ v in 𝓝 t, -(e * f + -(d * g)) * (g * (d + e * v))⁻¹ ∈ Complex.slitPlane := hDomain.1.1.1.2.2.mono fun v hv => by
    rw [mul_inv]
    convert hv using 1
    ring
  have lin2 : ∀ᶠ v in 𝓝 t, -(e * f + -(d * g)) * (g * (d + e * v))⁻¹ ∈ Complex.slitPlane :=
    hLast
  have cut3 : ∀ᶠ v in 𝓝 t, (e * f + -(d * g)) * (2 * a + s * v) * ((d + e * v)⁻¹ * (s * f + -(2 * a * g))⁻¹) ∈
      Complex.slitPlane :=
    hDomain.1.1.2.2.mono fun _ hv => hv
  obtain ⟨g1, g2, g3⟩ := hasDerivAt_ellipticPi_sqrt_linear_ratio_quadratic_complex (t := t) (a := a) (b := 0) (c := c) (d := d) (e := e) (f := f) (g := g)
    (R := s) (S := fun v => a + c * v ^ 2) (n := e * (2 * c * f + -(g * s)) * ((2 * c * d + -(e * s))⁻¹ * g⁻¹))
    (m := (s * d + -(2 * a * e)) * (2 * c * f + -(g * s)) * ((2 * c * d + -(e * s))⁻¹ * (s * f + -(2 * a * g))⁻¹))
    (M₁ := fun v => (e * f + -(d * g)) * (s + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * s))⁻¹))
    (M₂ := fun v => (e * f + -(d * g)) * (2 * a + s * v) * ((d + e * v)⁻¹ * (s * f + -(2 * a * g))⁻¹))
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
    generalize ComplexFunctions.sqrt (2 * a * c * s⁻¹ + c * v) = y at *
    have h4 : ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt 2 * y) * y⁻¹ = 2 := by
      rw [show ComplexFunctions.sqrt 2 * (ComplexFunctions.sqrt 2 * y) * y⁻¹ = ComplexFunctions.sqrt 2 ^ 2 * (y * y⁻¹) by ring, h2, mul_inv_cancel₀ h3, mul_one]
    linear_combination (ComplexFunctions.sqrt (2 * c * f + -(g * s)) * (d + e * v) *
      ComplexFunctions.sqrt ((e * f + -(d * g)) * (s + 2 * c * v) * ((d + e * v)⁻¹ * (2 * c * f + -(g * s))⁻¹)) *
      ComplexFunctions.sqrt ((e * f + -(d * g)) * (2 * a + s * v) * ((d + e * v)⁻¹ * (s * f + -(2 * a * g))⁻¹)) *
      ((ComplexFunctions.sqrt (a + c * v ^ 2))⁻¹ * ((ComplexFunctions.sqrt (2 * c * d + -(e * s)))⁻¹ * g⁻¹)) *
      Heads.complexEllipticPi (e * (2 * c * f + -(g * s)) * ((2 * c * d + -(e * s))⁻¹ * g⁻¹))
        (ComplexFunctions.arcsin (ComplexFunctions.sqrt (2 * c * d + -(e * s)) * ComplexFunctions.sqrt (f + g * v) *
          ((ComplexFunctions.sqrt (d + e * v))⁻¹ * (ComplexFunctions.sqrt (2 * c * f + -(g * s)))⁻¹)))
        ((s * d + -(2 * a * e)) * (2 * c * f + -(g * s)) * ((2 * c * d + -(e * s))⁻¹ * (s * f + -(2 * a * g))⁻¹))) * h4

/-- Near any point there are smaller neighborhoods on which all kernel terms
have values and avoid their cuts. Constant kernel terms that equal `1` are
already off cut and do not need a nonzero derivative. -/
private theorem frequently_on_kernel_chart {A : Expr → ℂ → Prop} {f : Expr → ℂ → ℂ}
    {es : List Expr} (h : ∀ t : ℂ, ∀ᶠ s in 𝓝[≠] t, ∀ e ∈ es,
      (∀ᶠ v in 𝓝 s, A e v) ∧ (HasNonzeroDerivativeNear s (f e) ∨ ∀ᶠ v in 𝓝 s, f e v ∈ Complex.slitPlane))
    (t : ℂ) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, ∀ e ∈ es, A e v ∧ f e v ∈ Complex.slitPlane := by
  induction es generalizing t with
  | nil => exact .of_forall fun _ => .of_forall fun _ => by simp
  | cons e es ih =>
    have h1 := ih (fun t => (h t).mono fun s hs e he => hs e (List.mem_cons_of_mem _ he)) t
    refine frequently_nhds_iff.2 fun U hU hUo => ?_
    obtain ⟨s₀, hsU₀, hs₀⟩ := frequently_nhds_iff.1 h1 U hU hUo
    have hU₀ : ∀ᶠ s in 𝓝 s₀, s ∈ U := hUo.mem_nhds hsU₀
    obtain ⟨s, ⟨hsU, hs⟩, hp⟩ := (((hU₀.and hs₀.eventually_nhds).filter_mono nhdsWithin_le_nhds).and (h s₀)).exists
    obtain ⟨hd, h2⟩ := hp e List.mem_cons_self
    have h3 : ∃ᶠ q in 𝓝 s, ∀ᶠ v in 𝓝 q, f e v ∈ Complex.slitPlane :=
      h2.elim (·.frequently_slitPlane) fun h => (eventually_eventually_nhds.2 h).frequently
    have hU₁ : ∀ᶠ v in 𝓝 s, v ∈ U := hUo.mem_nhds hsU
    obtain ⟨q, hq, hqU, hqs, hqd⟩ := (h3.and_eventually (hU₁.and
      ((eventually_eventually_nhds.2 hs).and (eventually_eventually_nhds.2 hd)))).exists
    refine ⟨q, hqU, ?_⟩
    filter_upwards [hq, hqs, hqd] with v h4 h5 h6
    exact List.forall_mem_cons.2 ⟨⟨h6, h4⟩, h5⟩

private theorem principal_cuts (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hcs : ∀ c ∈ rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.conditions,
      ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complex env c)
    (t : ℂ) (hF : ∀ᶠ v in 𝓝 t, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.body) :
    ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      .complex ["x"] (Function.update env "x" v) (undefinedOnBranchCutsOf rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.body rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.offCutComplex) := by
  have h := frequently_on_kernel_chart
    (es := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.offCutComplex)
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
  simp [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, evalWithPowers, PrincipalDomain.complex, Expr.variesWith, Expr.varList, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, intValue?_two_complex] at hcs
  generalize ha : env "a" = a, hc : env "c" = c, hd' : env "d" = d, he' : env "e" = e, hf : env "f" = f, hg : env "g" = g at *
  generalize hsq : ComplexFunctions.sqrt (-(4 * a * c)) = s at *
  obtain ⟨e0, g0, a0, c0, u2, u4, T0, D0⟩ := hcs
  have T1 : s * f + -(2 * a * g) ≠ 0 := fun h => T0 (by linear_combination h)
  have P0 : 2 * c * d + -(e * s) ≠ 0 := fun h => u4 ((complex_sqrt_eq_zero _).2 h)
  have Q0 : 2 * c * f + -(g * s) ≠ 0 := fun h => u2 ((complex_sqrt_eq_zero _).2 h)
  have hl : ∀ᶠ u in 𝓝[≠] t, d + e * u ≠ 0 := by
    have : Differentiable ℂ fun v : ℂ => d + e * v := by fun_prop
    by_cases h0 : d + e * t = 0
    · filter_upwards [self_mem_nhdsWithin] with u hu h1
      exact hu (mul_left_cancel₀ e0 (by linear_combination h1 - h0))
    · exact (this.continuous.continuousAt.eventually_ne h0).filter_mono nhdsWithin_le_nhds
  filter_upwards [hl] with u hu w hw
  have hu' : ∀ᶠ v in 𝓝 u, d + e * v ≠ 0 :=
    (show Continuous fun v : ℂ => d + e * v by fun_prop).continuousAt.eventually_ne hu
  simp only [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant, rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl <;> refine ⟨hu'.mono fun v hv => ?_, ?_⟩
  all_goals try
    simp [HasValueOffCuts, evalWithPowers, PowerExtension.complexWithHeads,
      PrincipalDomain.complex, Expr.variesWith, Expr.varList, Expr.closed, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, intValue?_two_complex, Function.update,
      ha, hc, hd', he', hf, hg, hsq, T0, Q0, g0, hv]
  · refine .inl ((linear_hasNonzeroDerivativeNear (α := -s) (β := 2 * c) (mul_ne_zero two_ne_zero c0)).congr fun v => ?_)
    simp [evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hc, hsq]
  · refine (linear_ratio_varies_or_mem_slitPlane (A := (e * f + -(d * g)) * s * (2 * c * f + -(g * s))⁻¹)
      (B := (e * f + -(d * g)) * (2 * c) * (2 * c * f + -(g * s))⁻¹) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 P0) (inv_ne_zero Q0))
      linear_combination h0
    · simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linear_ratio_varies_or_mem_slitPlane (A := (e * f + -(d * g)) * (2 * a) * (s * f + -(2 * a * g))⁻¹)
      (B := (e * f + -(d * g)) * s * (s * f + -(2 * a * g))⁻¹) rfl (fun h0 => .of_forall fun v => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · have h1 : s * d + -(2 * a * e) = 0 := by
        refine (mul_eq_zero.1 (?_ : ((e * f + -(d * g)) * (s * f + -(2 * a * g))⁻¹) * (s * d + -(2 * a * e)) = 0)).resolve_left
          (mul_ne_zero D0 (inv_ne_zero T1))
        linear_combination h0
      linear_combination -(f + g * v) * (s * f + -(2 * a * g))⁻¹ * h1 + (d + e * v) * mul_inv_cancel₀ T1
    · simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hc, hd', he', hf, hg, hsq]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, ha, hc, hd', he', hf, hg, hsq]
      ring
  · refine (linear_ratio_varies_or_mem_slitPlane (A := -(e * f + -(d * g)) * g⁻¹) (B := 0) rfl (fun h0 => ?_) hu').imp
        (fun h => h.congr fun v => ?_) fun h => h.mono fun v hv => ?_
    · refine absurd ?_ (mul_ne_zero (mul_ne_zero D0 e0) (inv_ne_zero g0))
      linear_combination h0
    · simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hd', he', hf, hg]
      ring
    · convert hv using 1
      simp [evalWithPowers, K.pow_neg_one, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, hd', he', hf, hg]
      ring

theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant_holds_complex :
    rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant.heads .complex := by
  refine ⟨ellipticPi_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_, principal_derivative E hE⟩⟩
  · intro _ env hc t hF
    exact principal_cuts E env hc t hF
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)

private theorem sqrt_neg_four : ComplexFunctions.sqrt (-4 : ℂ) = 2 * Complex.I := by
  rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : (-4 : ℂ) ≠ 0)]
  rw [show (-4 : ℂ) = ((4 : ℝ) : ℂ) * (-1) by norm_num, Complex.log_ofReal_mul (by norm_num) (by norm_num),
    Complex.log_neg_one, add_mul, Complex.exp_add]
  rw [show (Real.pi : ℂ) * Complex.I * 2⁻¹ = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]
  have hs := complex_sqrt_ofReal (show (0 : ℝ) ≤ 4 by norm_num)
  have e : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [e] at hs
  congr 1
  have hs' : ComplexFunctions.sqrt ((4 : ℝ) : ℂ) = 2 := by simpa using hs
  calc
    Complex.exp ((Real.log 4 : ℂ) * 2⁻¹) = ComplexFunctions.sqrt ((4 : ℝ) : ℂ) := by
      rw [ComplexFunctions.sqrt, Complex.cpow_def_of_ne_zero (by norm_num : ((4 : ℝ) : ℂ) ≠ 0),
        ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 4)]
    _ = 2 := hs'

/-- At `a=c=d=e=f=1`, `g=-1`, `x=0`, all four kernel terms are off cut
although the stationary radicand is `-4`. -/
theorem rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant_instance_complex :
    let env : String → ℂ := fun k => if k = "g" then -1 else 1
    let r := rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant
    (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues .complex .complex .complex env c) ∧
    HasValueOffCuts FieldInterpretation.complex PowerExtension.complex .complex ["x"]
      (Function.update env "x" 0) (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  have hhalf : ¬ ∃ k : ℤ, (2 : ℂ)⁻¹ = k := fun ⟨k, hk⟩ => one_half_ne_int (𝕜 := ℂ) k (by simpa [one_div] using hk)
  have hnone : intValue? ((2 : ℂ)⁻¹) = none := by
    cases h : intValue? ((2 : ℂ)⁻¹) with
    | none => rfl
    | some k => exact (hhalf ⟨k, (intValue?_eq_some_iff _ _).1 h⟩).elim
  norm_num [rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedFormWithPrincipalDiscriminant,
    rubi01_01_02_09Rule094SqrtLinearOverProductOfSqrtLinearAndSqrtQuadraticBinomialClosedForm,
    ConditionHoldsWithPrincipalValues, HasValueOffCuts, undefinedOnBranchCutsOf, evalWithPowers, Expr.variesWith,
    Expr.varList, Expr.closed, PrincipalDomain.complex, FieldInterpretation.complex, PowerExtension.complex,
    Function.update, Complex.cpow_neg_one, Complex.cpow_two, intValue?_two_complex, intValue?_neg_one_complex,
    Complex.mem_slitPlane_iff, Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, complex_sqrt_eq_zero, complex_sqrt_one,
    sqrt_neg_four, div_eq_mul_inv, hhalf, hnone]
  constructor <;> intro hr hi
  · have h := (complex_sqrt_eq_zero (2 + 2 * Complex.I)).1 (Complex.ext (by simp [hr]) (by simp [hi]))
    have hr' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hr'
  · have h := (complex_sqrt_eq_zero (2 + -(2 * Complex.I))).1 (Complex.ext (by simp [hr]) (by simp [hi]))
    have hr' := congrArg Complex.re h
    norm_num [Complex.add_re, Complex.mul_re] at hr'

end OSR.Rubi

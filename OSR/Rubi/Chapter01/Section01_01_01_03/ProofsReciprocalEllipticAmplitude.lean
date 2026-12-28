module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
public import OSR.Toolkit.EllipticArc
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots

@[expose] public noncomputable section

/-! # Reciprocal elliptic amplitudes without nonzero intercepts

The reciprocals in the written result use the slopes and the determinant,
not the intercepts. Over ℝ the second elliptic radicand is a quotient of
positive quantities, regardless of the sign of the subtrahend in its numerator.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The same reciprocal-amplitude formula without nonzero intercepts. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude : CalculusRule :=
  { rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate.id ++ "OnRealReciprocalAmplitude"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:49"
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- The inherited meaning of EllipticF. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.heads : List HeadSemantics := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads

/-- The same reciprocal-amplitude formula without nonzero intercepts. -/
def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate.id ++ "OnRealReciprocalAmplitude"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:44"
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- The inherited meaning of EllipticF. -/
def rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads

/-- The same reciprocal-amplitude formula without nonzero intercepts. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests : CalculusRule :=
  { rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate.id ++ "WithoutInterceptTests"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:49"
    conditions := [.gt (.app2 .mul (.var "d") (.pow (.var "b") (.int (-1)))) (.int 0),
    .gt (.app2 .mul (.var "f") (.pow (.var "b") (.int (-1)))) (.int 0),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "d")) (.pow (.var "b") (.int (-1)))) (.var "c"),
    .ge (.app2 .mul (.app2 .mul (.var "a") (.var "f")) (.pow (.var "b") (.int (-1)))) (.var "e"),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0),
    .ne (.app2 .add (.app2 .mul (.var "b") (.var "e")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0)] }

/-- The inherited meaning of EllipticF. -/
def rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.heads : List HeadSemantics := rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads

private theorem real_sqrt_one_sub_div (E : HeadInterpretation ℝ) (X δ : ℝ)
    (hX : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) X)
    (hY : SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (X - δ)) :
    SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (1 - δ * X⁻¹) ∧
      Real.sqrt (1 - δ * X⁻¹) = Real.sqrt (X - δ) * (Real.sqrt X)⁻¹ := by
  have hx : 0 < X := lt_of_le_of_ne hX.1.2 (Ne.symm hX.2)
  have hy : 0 < X - δ := lt_of_le_of_ne hY.1.2 (Ne.symm hY.2)
  have h : 1 - δ * X⁻¹ = (X - δ) / X := by field_simp
  have hp : 0 < 1 - δ * X⁻¹ := h ▸ div_pos hy hx
  exact ⟨⟨⟨hX.1.1, hp.le⟩, hp.ne'⟩, by rw [h, Real.sqrt_div hy.le, div_eq_mul_inv]⟩

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (S : PositivityLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (Q : SqrtOneSubDivLaw I)
    : AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.conditions rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.body rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hd⟩, ⟨-, hf⟩, ⟨-, hc⟩, ⟨-, he⟩, b0, d0, f0, n2⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 :=
    h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul hv.2)
  have he : I.lt 0 ((a * f + -(b * e)) * f⁻¹) := by
    have := S.mul _ _ (S.sub _ _ (he.resolve_right fun h => n2 (by rw [← h]; field_simp; ring)))
      (S.inv _ hf)
    rwa [show (a * f * b⁻¹ - e) * (f * b⁻¹)⁻¹ = (a * f + -(b * e)) * f⁻¹ by field_simp; ring] at this
  obtain ⟨D1, D0⟩ := SquareRootDefinedAndNonzero.of_pos R he
  have D2 := R.root_ne_zero D1 D0
  have D3 := R.sq _ D1
  have hf' := S.inv _ hf
  have hd' := S.inv _ hd
  obtain ⟨M1, M0⟩ := R.pos _ hf'
  obtain ⟨N1, N0⟩ := R.pos _ hd'
  have M2 := R.root_ne_zero M1 M0
  have N2 := R.root_ne_zero N1 N0
  have hdf := S.mul _ _ hd hf'
  have edf : d * b⁻¹ * (f * b⁻¹)⁻¹ = d * f⁻¹ := by field_simp
  rw [edf] at hdf
  obtain ⟨L1, L0⟩ := R.pos _ hdf
  have L2 := R.root_ne_zero L1 L0
  have e1 : I.root (f * b⁻¹)⁻¹ 2 = I.root (d * b⁻¹)⁻¹ 2 * I.root (d * f⁻¹) 2 := by
    have h : (f * b⁻¹)⁻¹ = (d * b⁻¹)⁻¹ * (d * f⁻¹) := by field_simp
    rw [h] at M1 ⊢
    exact (R.mul _ _ hd' M1).2
  have N3 := R.sq _ N1
  -- `1 - w² = (b/f) (e + f x)/(a + b x)` and `1 - m w² = (b/d) (c + d x)/(a + b x)`
  have h1 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (f * b⁻¹)⁻¹ 2 * I.root (e + f * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, s2] with v hx hs
    obtain ⟨k1, k2⟩ := SquareRootDefinedAndNonzero.mul R S hf' hs
    have k3 : (f * b⁻¹)⁻¹ * (e + f * v) = a + b * v - (a * f + -(b * e)) * f⁻¹ := by field_simp; ring
    rw [k3] at k1 k2
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, ← k2]
    exact Q _ _ he hx k1
  have h2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (d * b⁻¹)⁻¹ 2 * I.root (c + d * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, r2] with v hx hs
    obtain ⟨k1, k2⟩ := SquareRootDefinedAndNonzero.mul R S hd' hs
    have hX := hx.2
    have k4 : (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        ((a * f + -(b * e)) * f⁻¹ * (a + b * v)⁻¹) = (a - b * c * d⁻¹) * (a + b * v)⁻¹ := by
      rw [show a * f + -(b * e) = -(b * e + -(a * f)) by ring]
      generalize b * e + -(a * f) = E at n2 ⊢
      field_simp; ring
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, k4, ← k2]
    rcases hc with hc | hc
    · have h3 : I.lt 0 (a - b * c * d⁻¹) := by
        have := S.mul _ _ (S.sub _ _ hc) hd'
        rwa [show (a * d * b⁻¹ - c) * (d * b⁻¹)⁻¹ = a - b * c * d⁻¹ by field_simp] at this
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v - (a - b * c * d⁻¹) := by field_simp; ring
      rw [k3] at k1 ⊢
      exact Q _ _ h3 hx k1
    · have h3 : a - b * c * d⁻¹ = 0 := by rw [← hc]; field_simp; ring
      have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v := by rw [← hc]; field_simp
      rw [h3, k3, zero_mul, sub_zero, R.root_one, mul_inv_cancel₀ (hx.ne R)]
      exact ⟨SquareRootDefinedAndNonzero.of_pos R R.one_pos, rfl⟩
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have x3 := x2.self_of_nhds
  have dX : HasDerivAt (fun v => I.root (a + b * v) 2) (2⁻¹ * (I.root (a + b * t) 2)⁻¹ * b) t :=
    HasDerivAt.comp (h := fun v => a + b * v) (h₂ := fun w => I.root w 2) t (Rt _ x3.1 x3.2) hX
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (h1.mono fun v h => h.1) (h2.mono fun v h => h.1)
    ((dX.fun_inv (x3.ne R)).const_mul _)
  refine ⟨⟨⟨⟨.inl f0, L1⟩, ⟨.inl f0, D1⟩, .inl ⟨d0, D2⟩⟩,
    ⟨⟨⟨⟨.inl f0, D1⟩, x1, x2.mono fun v h => .inl (h.ne R)⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).neg.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2, e1]
  have z1 := x3.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  have := R.two_ne
  have N4 : I.root (d * b⁻¹)⁻¹ 2 ^ 2 * d = b := by rw [N3]; field_simp
  generalize I.root (d * b⁻¹)⁻¹ 2 = N at *
  generalize I.root (d * f⁻¹) 2 = L at *
  generalize I.root ((a * f + -(b * e)) * f⁻¹) 2 = D at *
  field_simp
  rw [show d * N ^ 2 = b by linear_combination N4]

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_holds_of_laws (H : ∀ X δ, SquareRootDefinedAndNonzero I X → SquareRootDefinedAndNonzero I (X - δ) →
      SquareRootDefinedAndNonzero I (1 - δ * X⁻¹) ∧ I.root (1 - δ * X⁻¹) 2 = I.root (X - δ) 2 * (I.root X 2)⁻¹)
    (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (S : PositivityLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    (Q : SqrtOneSubDivLaw I)
    : AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.conditions rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.body rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hd⟩, ⟨-, hf⟩, ⟨-, he⟩, b0, d0, f0, n2⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 :=
    h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul hv.2)
  have he : I.lt 0 ((a * f + -(b * e)) * f⁻¹) := by
    have := S.mul _ _ (S.sub _ _ (he.resolve_right fun h => n2 (by rw [← h]; field_simp; ring)))
      (S.inv _ hf)
    rwa [show (a * f * b⁻¹ - e) * (f * b⁻¹)⁻¹ = (a * f + -(b * e)) * f⁻¹ by field_simp; ring] at this
  obtain ⟨D1, D0⟩ := SquareRootDefinedAndNonzero.of_pos R he
  have D2 := R.root_ne_zero D1 D0
  have D3 := R.sq _ D1
  have hf' := S.inv _ hf
  have hd' := S.inv _ hd
  obtain ⟨M1, M0⟩ := R.pos _ hf'
  obtain ⟨N1, N0⟩ := R.pos _ hd'
  have M2 := R.root_ne_zero M1 M0
  have N2 := R.root_ne_zero N1 N0
  have hdf := S.mul _ _ hd hf'
  have edf : d * b⁻¹ * (f * b⁻¹)⁻¹ = d * f⁻¹ := by field_simp
  rw [edf] at hdf
  obtain ⟨L1, L0⟩ := R.pos _ hdf
  have L2 := R.root_ne_zero L1 L0
  have e1 : I.root (f * b⁻¹)⁻¹ 2 = I.root (d * b⁻¹)⁻¹ 2 * I.root (d * f⁻¹) 2 := by
    have h : (f * b⁻¹)⁻¹ = (d * b⁻¹)⁻¹ * (d * f⁻¹) := by field_simp
    rw [h] at M1 ⊢
    exact (R.mul _ _ hd' M1).2
  have N3 := R.sq _ N1
  -- `1 - w² = (b/f) (e + f x)/(a + b x)` and `1 - m w² = (b/d) (c + d x)/(a + b x)`
  have h1 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (f * b⁻¹)⁻¹ 2 * I.root (e + f * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, s2] with v hx hs
    obtain ⟨k1, k2⟩ := SquareRootDefinedAndNonzero.mul R S hf' hs
    have k3 : (f * b⁻¹)⁻¹ * (e + f * v) = a + b * v - (a * f + -(b * e)) * f⁻¹ := by field_simp; ring
    rw [k3] at k1 k2
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, ← k2]
    exact Q _ _ he hx k1
  have h2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) ∧
      I.root (1 - (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        (I.root ((a * f + -(b * e)) * f⁻¹) 2 * (I.root (a + b * v) 2)⁻¹) ^ 2) 2 =
        I.root (d * b⁻¹)⁻¹ 2 * I.root (c + d * v) 2 * (I.root (a + b * v) 2)⁻¹ := by
    filter_upwards [x2, r2] with v hx hs
    obtain ⟨k1, k2⟩ := SquareRootDefinedAndNonzero.mul R S hd' hs
    have hX := hx.2
    have k4 : (f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) *
        ((a * f + -(b * e)) * f⁻¹ * (a + b * v)⁻¹) = (a - b * c * d⁻¹) * (a + b * v)⁻¹ := by
      rw [show a * f + -(b * e) = -(b * e + -(a * f)) by ring]
      generalize b * e + -(a * f) = E at n2 ⊢
      field_simp; ring
    rw [mul_pow, inv_pow, D3, R.sq _ hx.1, k4, ← k2]
    have k3 : (d * b⁻¹)⁻¹ * (c + d * v) = a + b * v - (a - b * c * d⁻¹) := by field_simp; ring
    rw [k3] at k1 ⊢
    exact H _ _ hx k1
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  have x3 := x2.self_of_nhds
  have dX : HasDerivAt (fun v => I.root (a + b * v) 2) (2⁻¹ * (I.root (a + b * t) 2)⁻¹ * b) t :=
    HasDerivAt.comp (h := fun v => a + b * v) (h₂ := fun w => I.root w 2) t (Rt _ x3.1 x3.2) hX
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_of_arcsin (h1.mono fun v h => h.1) (h2.mono fun v h => h.1)
    ((dX.fun_inv (x3.ne R)).const_mul _)
  refine ⟨⟨⟨⟨.inl f0, L1⟩, ⟨.inl f0, D1⟩, .inl ⟨d0, D2⟩⟩,
    ⟨⟨⟨⟨.inl f0, D1⟩, x1, x2.mono fun v h => .inl (h.ne R)⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).neg.congr_deriv ?_⟩
  rw [h1.self_of_nhds.2, h2.self_of_nhds.2, e1]
  have z1 := x3.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  have := R.two_ne
  have N4 : I.root (d * b⁻¹)⁻¹ 2 ^ 2 * d = b := by rw [N3]; field_simp
  generalize I.root (d * b⁻¹)⁻¹ 2 = N at *
  generalize I.root (d * f⁻¹) 2 = L at *
  generalize I.root ((a * f + -(b * e)) * f⁻¹) 2 = D at *
  field_simp
  rw [show d * N ^ 2 = b by linear_combination N4]

end

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.heads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude .real :=
  ⟨ellipticF_allHeadsHaveMeaning_real, fun E hE => rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_holds_of_laws (real_sqrt_one_sub_div E) (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E)
    (EllipticIntegralDerivativeLaws.real E) (PositivityLaws.real E) (EllipticFHeadHasItsMeaning.real hE) InverseFunctionDerivativeLaws.real.root (SqrtOneSubDivLaw.real E)⟩

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_instance_real :
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "c" then 2 else 1
    (∀ q ∈ rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.conditions, ConditionHoldsWithPowers .real .real env q) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.body := by
  norm_num [rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real,
    (intValue?_eq_some_iff (2 : ℝ) 2).2 rfl]

theorem rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.heads rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude .real :=
  rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_holds_real

theorem rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude_instance_real :
    let env : String → ℝ := fun s => if s = "e" then 0 else if s = "c" then 2 else 1
    (∀ q ∈ rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.conditions, ConditionHoldsWithPowers .real .real env q) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude.body := by
  norm_num [rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerateOnRealReciprocalAmplitude, rubi01_01_01_03Version4_16Rule044OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real,
    (intValue?_eq_some_iff (2 : ℝ) 2).2 rfl]

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.heads rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests .complex := .of_off_all_cuts (by decide) <|
  ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E)
    (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (EllipticFHeadHasItsMeaning.complex hE) InverseFunctionDerivativeLaws.complex.root (SqrtOneSubDivLaw.complex E)⟩

theorem rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests_instance_complex :
    let env : String → ℂ := fun s => if s = "c" ∨ s = "e" then 0 else 1
    (∀ q ∈ rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.conditions, ConditionHoldsWithPowers .complex .complex env q) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests.body := by
  norm_num [rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithoutInterceptTests, rubi01_01_01_03Rule049OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero]

end OSR.Rubi

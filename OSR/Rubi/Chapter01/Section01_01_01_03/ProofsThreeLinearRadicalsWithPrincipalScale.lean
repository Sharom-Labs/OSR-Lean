module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticArc

@[expose] public noncomputable section

/-! # Three linear radicals with a principal complex scale

The constant square root of `-b/d` can have either sign: it cancels between
the amplitude derivative and the prefactor. Its square is what fixes the
two radicands. Over ℂ take the principal value, including negative `-b/d`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def scale : Expr := .app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))

/-- The written formula for the principal square root of any nonzero scale. -/
def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:52"
    conditions := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate.conditions.dropLast }

def rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads

/-- The written formula for the principal square root of any nonzero scale. -/
def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:46"
    conditions := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate.conditions.dropLast }

def rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads := rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate.heads


section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

private def scaleParam := rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.withRootAsParameter scale "Q"

private theorem scaleParam_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (S : PositivityLaws I) (rd : EllipticFHeadHasItsMeaning I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivativeHoldsForAllExponents I P "x" scaleParam.conditions scaleParam.body scaleParam.result := by
  intro env hcs t hF
  simp [scaleParam, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, scale,
    Condition.replaceConstant, Expr.replaceConstant, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "Q" = Q, env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨⟨-, hQ⟩, ⟨-, hc⟩, ⟨-, ha⟩, -, a0, b0, c0, d0, e0, f0⟩ := hcs
  have ha : I.lt 0 ((b * e + -(a * f)) * b⁻¹) := by simpa [mul_comm] using S.inv _ ha
  have hc : I.lt 0 ((b * c + -(a * d)) * b⁻¹) := by simpa [mul_comm] using S.inv _ hc
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (a + b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (a + b * v) :=
    (x1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => a + b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b).const_add a
  obtain ⟨A1, A0⟩ := SquareRootDefinedAndNonzero.of_pos R ha
  obtain ⟨C1, C0⟩ := SquareRootDefinedAndNonzero.of_pos R hc
  have A2 := R.root_ne_zero A1 A0
  have C2 := R.root_ne_zero C1 C0
  have Q2 : Q ≠ 0 := by
    intro h
    exact (neg_ne_zero.mpr (mul_ne_zero b0 (inv_ne_zero d0))) (by simpa [h] using hQ.symm)
  have C3 := R.sq _ C1
  have n1 : b * c + -(a * d) ≠ 0 := fun h => C0 (by rw [h, zero_mul])
  have n2 : b * e + -(a * f) ≠ 0 := fun h => A0 (by rw [h, zero_mul])
  have q2 : ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * Q⁻¹) ^ 2 = -(d * b⁻¹) * ((b * c + -(a * d)) * b⁻¹)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, pow_two Q, hQ]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_arcsin_sqrt R Rt (m := f * (b * c + -(a * d)) * ((b * e + -(a * f))⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root ((b * c + -(a * d)) * b⁻¹) 2)⁻¹ * Q⁻¹))
    (fun v => by
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      rw [← hD]
      ring) (fun v => by
      rw [q2]
      generalize hD : b * c + -(a * d) = D at n1 ⊢
      generalize hE : b * e + -(a * f) = E at n2 ⊢
      field_simp
      rw [← hE]
      ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨.inl b0, A1⟩, .inl ⟨b0, A2⟩⟩,
    ⟨⟨⟨x1, ⟨.inl b0, C1⟩, .inl ⟨Q2, C2⟩⟩, g1⟩, .inl ⟨d0, n2⟩⟩, g2⟩,
    (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root ((b * e + -(a * f)) * b⁻¹) 2 = A at *
  generalize I.root ((b * c + -(a * d)) * b⁻¹) 2 = D at *
  field_simp

end

theorem rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter scale "Q" (by decide) ?_ ?_
  · intro E env hc
    simp [rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate] at hc
    have d0 : env "d" ≠ 0 := by tauto
    simp [scale, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers, d0]
  · exact ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => scaleParam_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E)
      (EllipticIntegralDerivativeLaws.complex E) (PositivityLaws.complex E) (EllipticFHeadHasItsMeaning.complex hE)
      InverseFunctionDerivativeLaws.complex.root⟩

theorem rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "c" then 3 else if s = "e" then 4 else 1
    (∀ c ∈ rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

theorem rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  exact rubi01_01_01_03Rule052OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex

theorem rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "c" then 3 else if s = "e" then 4 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Version4_16Rule046OneOverThreeSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff, Complex.cpow_neg_one, Complex.inv_re, Complex.inv_im, Complex.normSq_apply]

end OSR.Rubi

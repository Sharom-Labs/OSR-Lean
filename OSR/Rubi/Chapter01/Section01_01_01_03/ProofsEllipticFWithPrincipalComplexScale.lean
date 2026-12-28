module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.RootAsParameter
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.EllipticArc

@[expose] public noncomputable section

/-! # Elliptic F with the principal square root of the scale

The constant square root of `-b/d` can have either sign: it cancels between
the amplitude derivative and the prefactor. Its square is what fixes the
two radicands. Over ℂ take the principal value, including negative `-b/d`.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private def scale : Expr := .app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))

/-- The printed formula over ℂ without a sign constraint on the stationary root. -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:46"
    conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The same EllipticF meaning as in the original rule. -/
def rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads : List HeadSemantics := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads


/-- The printed formula over ℂ without a sign constraint on the stationary root. -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:47"
    conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The same EllipticF meaning as in the original rule. -/
def rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads : List HeadSemantics := rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads


/-- The printed formula over ℂ without a sign constraint on the stationary root. -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:41"
    conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The same EllipticF meaning as in the original rule. -/
def rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads


/-- The printed formula over ℂ without a sign constraint on the stationary root. -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate with
    id := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.id ++ "WithPrincipalComplexScale"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:42"
    conditions := [.gt (.var "c") (.int 0),
    .gt (.var "e") (.int 0),
    .ne (.var "b") (.int 0),
    .ne (.var "d") (.int 0)] }

/-- The same EllipticF meaning as in the original rule. -/
def rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate.heads


section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

private def scaleParam := rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.withRootAsParameter scale "Q"

private theorem scaleParam_holds_of_laws (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rd : EllipticFHeadHasItsMeaning I F DF)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivativeHoldsForAllExponents I P "x" scaleParam.conditions scaleParam.body scaleParam.result := by
  intro env hcs t hF
  simp [scaleParam, CalculusRule.withRootAsParameter, CalculusRule.mapExpressions, scale,
    Condition.replaceConstant, Expr.replaceConstant, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "Q" = Q at *
  obtain ⟨⟨-, hQ⟩, hc, ha, b0, d0⟩ := hcs
  obtain ⟨⟨⟨x1, r1⟩, s1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 * I.root (e + f * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (b * v) :=
    (x1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (left_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have r2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul (left_ne_zero_of_mul hv.2))
  have s2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (e + f * v) :=
    (s1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul hv.2)
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := SquareRootDefinedAndNonzero.of_pos R ha
  obtain ⟨C1, C0⟩ := SquareRootDefinedAndNonzero.of_pos R hc
  have A2 := R.root_ne_zero A1 A0
  have C2 := R.root_ne_zero C1 C0
  have Q2 : Q ≠ 0 := by
    intro h
    have hz : -(b * d⁻¹) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero b0 (inv_ne_zero d0))
    exact hz (by simpa [h] using hQ.symm)
  have C3 := R.sq _ C1
  have q2 : (Q⁻¹ * (I.root c 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, pow_two Q, hQ]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticF_arcsin_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := (Q⁻¹ * (I.root c 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨A1, .inl ⟨b0, A2⟩⟩, ⟨⟨⟨x1, C1, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  field_simp

end

theorem rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  refine holdsForAllExponentsWithHeads_of_root_as_parameter scale "Q" (by decide) ?_ ?_
  · intro E env hc
    simp [rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers] at hc
    have d0 : env "d" ≠ 0 := by tauto
    simp [scale, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, evalWithPowers, d0]
  · exact ⟨ellipticF_allHeadsHaveMeaning_complex, fun E hE => scaleParam_holds_of_laws
      (PowerDerivativeLaws.complexWithHeads E) (EllipticRadicandLaws.complex E)
      (EllipticIntegralDerivativeLaws.complex E) (EllipticFHeadHasItsMeaning.complex hE)
      InverseFunctionDerivativeLaws.complex.root⟩

theorem rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  exact rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex

theorem rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Rule047OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  exact rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex

theorem rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Version4_16Rule041OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex :
    rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.heads .complex := by
  exact rubi01_01_01_03Rule046OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_holds_complex

theorem rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale_instance_complex :
    let env : String → ℂ := fun s => if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.conditions, ConditionHoldsWithPowers .complex .complex env c) ∧
      DefinedWithPowers .complex .complex (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale.body := by
  norm_num [rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerateWithPrincipalComplexScale, rubi01_01_01_03Version4_16Rule042OneOverProductOfSqrtXAndTwoSqrtsOfLinearClosedFormNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.complex.pow_neg_one, FieldInterpretation.complex, PowerExtension.complex,
    (intValue?_eq_some_iff (2 : ℂ) 2).2 rfl, complex_sqrt_one, complex_sqrt_eq_zero, Complex.mem_slitPlane_iff]

end OSR.Rubi

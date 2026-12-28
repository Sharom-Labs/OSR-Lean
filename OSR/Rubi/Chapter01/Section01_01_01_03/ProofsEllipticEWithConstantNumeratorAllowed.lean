module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules039To052AndVersion4_16Rules036To046
public import OSR.Toolkit.EllipticArc
import OSR.FractionalPower.InverseFunctions
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt

@[expose] public noncomputable section

/-! # Elliptic E with a possibly constant numerator

The printed elliptic parameter is `c*f/(d*e)`. It allows `f = 0` and
`d*e = c*f`. The positive constant `e` ensures the numerator radical is
nonzero when the slope vanishes; at nonzero slope, local source definedness
already keeps its radicand nonzero.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed formula without a determinant or numerator slope test. -/
def rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm with
    id := rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.id ++ "WithConstantNumeratorAllowed"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:36"
    conditions := [.gt (.var "c") (.int 0),
.gt (.var "e") (.int 0),
.ne (.app2 .root (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.pow (.var "d") (.int (-1)))) (.int 2)) (.int 0),
.ne (.var "b") (.int 0),
.ne (.var "d") (.int 0)] }

/-- The same EllipticE meaning as in the original rule. -/
def rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.heads : List HeadSemantics := rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm.heads

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F E : 𝕜 → 𝕜 → 𝕜} {DF DE : 𝕜 → 𝕜 → Prop}

private theorem holds_of_laws [CompleteSpace 𝕜] (K : PowerDerivativeLaws I P) (R : EllipticRadicandLaws I P) (C : EllipticIntegralDerivativeLaws I F E DF DE)
    (rd : EllipticEHeadHasItsMeaning I E DE)
    (Rt : ∀ u, I.rootDefined u 2 → u ≠ 0 → HasDerivAt (fun w => I.root w 2) (2⁻¹ * (I.root u 2)⁻¹) u)
    : AntiderivativeHoldsForAllExponents I P "x" rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.conditions rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.body rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.result := by
  intro env hcs t hF
  simp [rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed, rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, rd.val, rd.dom, K.pow_neg_one]
    at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨hc, ha, ⟨⟨-, Q1⟩, Q2⟩, b0, d0⟩ := hcs
  obtain ⟨s1, ⟨x1, r1⟩, h0⟩ := hF
  have h0 : ∀ᶠ v in 𝓝 t, I.root (b * v) 2 * I.root (c + d * v) 2 ≠ 0 := h0.mono fun v hv => K.ne_zero_of_ne_zero_or_powDefined_neg_one (by simpa using hv)
  have x2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (b * v) :=
    (x1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (left_ne_zero_of_mul hv.2)
  have r2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (c + d * v) :=
    (r1.and h0).mono fun v hv => .of_root_ne_zero R hv.1 (right_ne_zero_of_mul hv.2)
  have s2 : ∀ᶠ v in 𝓝 t, SquareRootDefinedAndNonzero I (e + f * v) := by
    by_cases f0 : f = 0
    · exact .of_forall fun v => by simpa [f0] using SquareRootDefinedAndNonzero.of_pos R ha
    · exact s1.eventually_nhds.mono fun v hv => by
        have hd : HasStrictDerivAt (fun v => e + f * v) f v := by
          simpa using ((hasStrictDerivAt_id v).const_mul f).const_add e
        exact ⟨hv.self_of_nhds, R.radicand_ne (f := fun v => e + f * v) hd f0 hv⟩
  have hX : HasDerivAt (fun v => b * v) b t := by
    simpa using ((hasDerivAt_id' t).const_mul b)
  obtain ⟨A1, A0⟩ := SquareRootDefinedAndNonzero.of_pos R ha
  obtain ⟨C1, C0⟩ := SquareRootDefinedAndNonzero.of_pos R hc
  have A2 := R.root_ne_zero A1 A0
  have C2 := R.root_ne_zero C1 C0
  have C3 := R.sq _ C1
  have Q3 := R.sq _ Q1
  have q2 : ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹) ^ 2 = -(d * b⁻¹) * (c)⁻¹ := by
    rw [mul_pow, inv_pow, inv_pow, C3, Q3]; field_simp
  obtain ⟨g1, g2, g3⟩ := C.hasDerivAt_ellipticE_arcsin_sqrt R Rt (m := c * f * (e⁻¹ * d⁻¹)) hc ha hX
    (fun v => rfl) (r := fun v => c + d * v) (s := fun v => e + f * v)
    (q := ((I.root (-(b * d⁻¹)) 2)⁻¹ * (I.root (c) 2)⁻¹))
    (fun v => by rw [q2]; field_simp; ring) (fun v => by rw [q2]; field_simp; ring) x2 r2 s2
  have z1 := x2.self_of_nhds.ne R
  have z2 := r2.self_of_nhds.ne R
  have z3 := s2.self_of_nhds.ne R
  refine ⟨⟨⟨⟨A1, .inl b0⟩, .inl d0, Q1⟩, ⟨⟨⟨x1, ⟨C1, .inl d0, Q1⟩, .inl ⟨C2, Q2⟩⟩, g1⟩,
    .inl ⟨d0, A0⟩⟩, g2⟩, (g3.const_mul _).congr_deriv ?_⟩
  have := R.two_ne
  generalize I.root (-(b * d⁻¹)) 2 = Q at *
  field_simp

end

theorem rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.heads rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed .real :=
  ⟨ellipticE_allHeadsHaveMeaning_real, fun E hE => holds_of_laws (PowerDerivativeLaws.realWithHeads E) (EllipticRadicandLaws.real E)
    (EllipticIntegralDerivativeLaws.real E) (EllipticEHeadHasItsMeaning.real hE) InverseFunctionDerivativeLaws.real.root⟩

theorem rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed_instance_real :
    let env : String → ℝ := fun s => if s = "c" then 2 else if s = "d" then -1 else if s = "f" then 0 else 1
    (∀ c ∈ rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.conditions, ConditionHoldsWithPowers .real .real env c) ∧
      DefinedWithPowers .real .real (Function.update env "x" 1) rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed.body := by
  norm_num [rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedFormWithConstantNumeratorAllowed, rubi01_01_01_03Version4_16Rule036SqrtLinearOverProductOfSqrtXAndSqrtLinearClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    Function.update, PowerDerivativeLaws.real.pow_neg_one, FieldInterpretation.real, PowerExtension.real,
    (intValue?_eq_some_iff (2 : ℝ) 2).2 rfl]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_02_03.ProofsRules015To021WithPowersOfSinAndLinearInSin
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.ComplexTrigRadicand
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.RootQuotient

@[expose] public section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The printed reduction over ℂ, with no extra point exclusions. Instance:
`a=b=c=f=1, d=-1, e=π/4, x=0`. -/
theorem rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting_holds_complex :
    rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| by
  intro env hc t hF
  simp only [rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewriting,
    rubi04_01_02_03Rule021TwoSqrtsOfLinearInSinOverSinRewritingCopy,
    Toolkit.productExpression, Toolkit.sumExpression, variableExpression, integerExpression,
    rootExpression, powerExpression] at hc hF ⊢
  let L := InterpretationLaws.complex
  let K := PowerDerivativeLaws.complexWithHeads FieldInterpretation.complex.ext
  have hp2 (v : ℂ) : PowerExtension.complex.pow v 2 = v^2 := K.pow_two v
  have hp1 (v : ℂ) : PowerExtension.complex.pow v (-1) = v⁻¹ := K.pow_neg_one v
  simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, hp2, hp1,
    intValue?_two_complex, intValue?_neg_one_complex, FieldInterpretation.complex] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f at *
  obtain ⟨h₁, h₂, h₃, ha, hb, hf, hc, hd⟩ := hc
  obtain ⟨⟨hA, hB⟩, hs⟩ := hF
  have hs' : ∀ᶠ v in 𝓝 t, Complex.sin (e+f*v) ≠ 0 := hs.mono fun _ h => h.elim id (K.ne_zero _ _)
  let A := fun v => a + b * Complex.sin (e+f*v)
  let B := fun v => c + d * Complex.sin (e+f*v)
  let C := fun v => Complex.cos (e+f*v)
  let I := FieldInterpretation.complex
  let F := fun v => I.root (A v) 2 * I.root (B v) 2
  have Ax : A t ≠ 0 := complex_affine_sine_radicand_ne_zero I.ext hb hf (hA.mono fun _ h => (complex_root_two_defined_iff I.ext _).2 h)
  have Bx : B t ≠ 0 := complex_affine_sine_radicand_ne_zero I.ext hd hf (hB.mono fun _ h => (complex_root_two_defined_iff I.ext _).2 h)
  have prod (v : ℂ) : A v * B v = a*c*C v^2 := by
    have h₄ : b*c + a*d = 0 := (mul_eq_zero.1 (show (b*c + -(a*d))*(b*c + a*d)=0 by
      linear_combination -c^2*h₂ + a^2*h₃)).resolve_left h₁
    have h₅ : b*d + a*c = 0 := mul_left_cancel₀ hd (by linear_combination c*h₄ - b*h₃)
    dsimp [A,B,C]
    linear_combination Complex.sin (e+f*v)*h₄ + Complex.sin (e+f*v)^2*h₅ - a*c*Complex.sin_sq_add_cos_sq (e+f*v)
  have Cx : C t ≠ 0 := by
    intro z
    exact mul_ne_zero Ax Bx (by rw [prod, z]; ring)
  have hC : ContinuousAt C t := by dsimp [C]; fun_prop
  have hAc : ContinuousAt A t := by dsimp [A]; fun_prop
  have hBc : ContinuousAt B t := by dsimp [B]; fun_prop
  have Ac : A t ∈ Complex.slitPlane := hA.self_of_nhds.resolve_right Ax
  have Bc : B t ∈ Complex.slitPlane := hB.self_of_nhds.resolve_right Bx
  have hFcont : ContinuousAt F t :=
    ((continuousAt_cpow_const Ac).comp hAc).mul ((continuousAt_cpow_const Bc).comp hBc)
  have tK : ∀ᶠ v in 𝓝 t, (F v * (C v)⁻¹)^2 = a*c := by
    filter_upwards [hA, hB, hC.eventually_ne Cx] with v hvA hvB hvC
    dsimp only [F]
    rw [mul_pow, mul_pow, inv_pow, L.root_sq _ ((complex_root_two_defined_iff I.ext _).2 hvA),
      L.root_sq _ ((complex_root_two_defined_iff I.ext _).2 hvB), prod, mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 hvC), mul_one]
  have q := eventually_const_of_sq (hFcont.mul (hC.inv₀ Cx)) (mul_ne_zero ha hc) tK
  refine ⟨hs', fun Φ hΦ => ⟨⟨⟨hA, hB⟩, (hC.eventually_ne Cx).mono fun _ h => .inl h⟩, ?_⟩⟩
  refine ((hΦ.const_mul _).congr_of_eventuallyEq
    (q.mono fun v h => congrArg (· * Φ "osrIntegral1" v) h)).congr_deriv ?_
  have hst := hs'.self_of_nhds
  change F t * (C t)⁻¹ * (Complex.cos (e+f*t) * (Complex.sin (e+f*t))⁻¹) = _
  change Complex.cos (e+f*t) ≠ 0 at Cx
  dsimp [C, F, A, B]
  field_simp
  rfl

end OSR.Rubi

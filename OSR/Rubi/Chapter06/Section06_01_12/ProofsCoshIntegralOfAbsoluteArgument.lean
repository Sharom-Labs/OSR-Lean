module

public import OSR.Rubi.Chapter06.Section06_01_12.ProofsRule020CoshOfXPowerOverXClosedForm
import Mathlib.Analysis.Calculus.Deriv.Abs
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_05.Lemmas
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.PowerSubstitution
import OSR.Toolkit.ElementaryDerivatives

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `CoshIntegral[|d x^n|]/n` agrees with the printed real formula where
`d x^n > 0` and works on the other real components as well, by evenness of cosh. -/
def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument : CalculusRule :=
  { rubi06_01_12Rule020CoshOfXPowerOverXClosedForm with
    id := "integration.rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument"
    result := .app2 .mul (.head ⟨"rubi1", "CoshIntegral"⟩ (.args
      [.app1 .abs (.app2 .mul (.var "d") (.pow (.var "x") (.var "n")))])) (.pow (.var "n") (.int (-1)))
    offCutComplex := [] }

noncomputable def rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument.heads : List HeadSemantics :=
  rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads

theorem rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument.heads
      rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument.heads,
    rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads, Heads.coshIntegral], fun E hE env hc t hF => ?_⟩
  let K := PowerDerivativeLaws.realWithHeads E
  have chi := Section08_05.coshIntegral_derivativeLaws_real (hE.of_single_head
    (by simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument.heads,
      rubi06_01_12Rule020CoshOfXPowerOverXClosedForm.heads]))
  simp [rubi06_01_12Rule020CoshOfXPowerOverXClosedFormWithAbsoluteArgument, rubi06_01_12Rule020CoshOfXPowerOverXClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    chi.head, chi.dom, K.pow_neg_one] at hc hF ⊢
  generalize env "d" = d, env "n" = n at *
  have hp : ∀ᶠ x in 𝓝 t, (PowerExtension.realWithHeads E).powDefined x n := hF.1.1
  let z : ℝ → ℝ := fun x => d * (PowerExtension.realWithHeads E).pow x n
  have hz : ∀ᶠ x in 𝓝 t, z x ≠ 0 := hp.mono fun _ h => mul_ne_zero hc.1 ((PowerAlgebraLaws.real_with_heads E).ne_zero _ _ h)
  have z0 := hz.self_of_nhds
  have t0 := K.ne_zero _ _ hp.self_of_nhds
  have dz : HasDerivAt z (n * t⁻¹ * z t) t :=
    ((K.hasDerivAt_pow_div hp.self_of_nhds).const_mul d).congr_deriv (by dsimp [z]; ring)
  have ha : HasDerivAt (fun u => |z u|) (n * t⁻¹ * |z t|) t := by
    refine ((hasDerivAt_abs z0).comp t dz).congr_deriv ?_
    change SignType.sign (z t) * (n * t⁻¹ * z t) = n * t⁻¹ * |z t|
    rw [← sign_mul_self (z t)]
    ring
  have harg : ∀ᶠ x in 𝓝 t, 0 < |z x| := hz.mono fun _ h => abs_pos.mpr h
  obtain ⟨G', hG, hG'⟩ := chi.deriv _ harg.self_of_nhds
  refine ⟨⟨⟨⟨hp, Eventually.of_forall fun _ => trivial⟩, harg⟩, .inl hc.2⟩, ?_⟩
  change HasDerivAt (fun u => Heads.realCoshIntegral |z u| * n⁻¹) (Real.cosh (z t) * t⁻¹) t
  refine ((hG.comp t ha).mul_const n⁻¹).congr_deriv ?_
  change G' * |z t| = Real.cosh |z t| at hG'
  rw [Real.cosh_abs] at hG'
  rw [← hG']
  field_simp [hc.2]

end OSR.Rubi

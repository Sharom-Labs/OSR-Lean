module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter08.Section08_09.StatedRules001To043
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter08.Section08_09.Lemmas
import OSR.Rubi.Chapter08.Section08_09.ProofsRules014To042InClosedFormPart2
import OSR.Toolkit.PowerSubstitution

@[expose] public section
noncomputable section

/-! # Complex logarithm of a product logarithm -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
local notation "W" => Heads.complexProductLog

/-- The integrand requires the constant denominator factor to be nonzero. -/
def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors : CalculusRule := { rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm with
  id := "integration.rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors"
  legacyId := some "rubi:8 Special functions/8.9 Product logarithm function:33"
  conditions := [.ne (.var "a") (.int 0), .ne (.var "n") (.int 0)] }

noncomputable def rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors.heads : List HeadSemantics := [Heads.productLog]

theorem rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors.heads rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors .complex := .of_off_all_cuts (by decide) <| by
  refine Section08_09.holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative rfl
    (by simp [AllHeadsHaveMeaning, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors.heads, Heads.productLog]) fun E hE env hcs t hF => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  have wc := Section08_09.ProductLogarithmDerivativeLaws.complex (E := E) (hE.of_single_head (by simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors.heads]))
  simp [rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedFormWithWrittenDivisors, rubi08_09Rule033OneOverProductOfXAndLinearInProductLogOfXPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, wc.head, wc.dom,
    K.pow_neg_one] at hcs hF ⊢
  generalize env "a" = a, env "n" = n, env "d" = d at *
  casesm* _ ∧ _
  have hd : d ≠ 0 := by
    have hden : ∀ᶠ x in 𝓝 t,
        (x ≠ 0 ∧ d + d * W (a * (PowerExtension.complexWithHeads E).pow x n) ≠ 0) ∨
        (PowerExtension.complexWithHeads E).powDefined (x * (d + d * W (a * (PowerExtension.complexWithHeads E).pow x n))) (-1) := ‹_›
    intro h
    exact (hden.self_of_nhds.elim (fun hh => mul_ne_zero hh.1 hh.2) (K.ne_zero _ _)) (by simp [h])
  have ha : a ≠ 0 := ‹_›
  have hn0 : n ≠ 0 := ‹_›
  have hn : ∀ᶠ x in 𝓝 t, (PowerExtension.complexWithHeads E).powDefined x n := ‹_›
  have hD : ∀ᶠ x in 𝓝 t, a * (PowerExtension.complexWithHeads E).pow x n ∈ Heads.productLogPlane := ‹_›
  refine ⟨⟨⟨hn, hD⟩, Section08_09.hasNonzeroDerivativeNear_productLog_monomial ha hn0 hn hD⟩, fun hS => ⟨⟨⟨⟨hn, hD⟩,
    hS.mono fun x h => Complex.slitPlane_ne_zero h⟩, .inl ⟨hd, hn0⟩⟩, ?_⟩⟩
  have hw := Complex.slitPlane_ne_zero hS.self_of_nhds
  have h0 : t ≠ 0 := K.ne_zero _ _ hn.self_of_nhds
  have hz := wc.arg_ne _ hD.self_of_nhds hw
  have h1 := wc.one_add_ne _ hD.self_of_nhds
  refine (((Complex.hasDerivAt_log hS.self_of_nhds).comp t ((wc.deriv _ hD.self_of_nhds hw).comp t
    ((K.hasDerivAt_pow_div hn.self_of_nhds).const_mul a))).mul_const (n⁻¹ * d⁻¹)).congr_deriv ?_
  have hT := right_ne_zero_of_mul hz
  rw [show d + d * W (a * (PowerExtension.complexWithHeads E).pow t n) =
    d * (1 + W (a * (PowerExtension.complexWithHeads E).pow t n)) by ring]
  field_simp

end OSR.Rubi

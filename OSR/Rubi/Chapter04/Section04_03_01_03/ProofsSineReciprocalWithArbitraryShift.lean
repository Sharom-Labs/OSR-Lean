module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_03.StatedOffCutFactor
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.PowerSubstitution
import OSR.Rubi.Chapter04.Section04_03_01_03.ProofsOffCutFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Reciprocal trigonometric powers with an arbitrary branch shift -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For reciprocal bases off the slit, the extracted factor is 1 at every shift. -/
def rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut : CalculusRule :=
  { rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts with
    id := "integration.rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.1.3 (d sin)^m (a+b tan)^n:4"
    conditions := [.eq (.fn "k" (.args [(.var "m")])) (.fn "k" (.args [(.var "m")])), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.heads : List HeadSemantics := []

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.conditions rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.body rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut] at hc'
  simp only [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  exact ⟨hF.mono fun v hv => by
      slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut] at ⊢
      grind,
    ((hasNonzeroDerivativeNear_sine (E := E) (t := t) (a := (env "e")) (b := (env "f")) (by simp_all)).const_mul (c := (env "d")⁻¹) (by grind)).congr fun v => by
      slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut]
      ring⟩

set_option maxHeartbeats 800000 in
theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.heads rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut.heads])
    rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut_branch_cuts_thin_complex (.inl rfl) fun E => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut] at hc
  have near := hN.mono fun x hB => by
    obtain ⟨hF, hvsl⟩ := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ _
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hB)
    slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut] at hF
    slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.sin (z) * (env "d")⁻¹ = (env "d" * I.fn .csc (z))⁻¹ := by
      rw [L.fn.csc_eq, mul_inv_rev, inv_inv]
    have hd : P.powDefined (env "d" * I.fn .csc (z)) (env "m") := hF.1.2
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.sin z * (env "d")⁻¹ ∈ Complex.slitPlane := by
      slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut] at hvsl
      exact hvsl
    rw [hv] at hs
    have hu := inv_mem_slitPlane hs
    rw [inv_inv] at hu
    let K := I.ext.fn "k" [env "m"]
    let e := env "m" + -1 * K
    have du : P.powDefined (env "d" * I.fn .csc z) e := Or.inl hu
    have dv : P.powDefined (env "d" * I.fn .csc z)⁻¹ e := Or.inl hs
    have J := PowerIdentities.complexWithHeads E
    obtain ⟨dn, en⟩ := J.inv _ _ hd
    obtain ⟨dp, ep⟩ := J.inv _ _ (L.pow_neg_defined hd)
    obtain ⟨_, ef⟩ := J.inv _ _ (L.pow_neg_defined du)
    simp only [neg_neg] at dp ep ef
    rw [L.pow_neg hd] at ep
    rw [L.pow_neg du] at ef
    have hpval : (P.pow (env "d" * I.fn .csc z)⁻¹ (env "m"))⁻¹ = P.pow (env "d" * I.fn .csc z) (env "m") := by rw [ep, inv_inv]
    have hfac : P.pow (env "d" * I.fn .csc z) e * P.pow (env "d" * I.fn .csc z)⁻¹ e = 1 := by rw [ef, mul_inv_cancel₀ (L.pow_ne du)]
    rw [← hv] at dv dn en dp hpval hfac
    have hv0 := inv_ne_zero (L.pow.ne_zero _ _ hd)
    rw [← hv] at hv0
    exact And.intro hF (And.intro hc0 (And.intro hv0 (And.intro du (And.intro dv
      (And.intro dp (And.intro dn (And.intro (L.pow_ne dp) (And.intro hpval (And.intro en hfac)))))))))

  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut]
  slope_values [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts]
  simp only [undefinedOnBranchCutsOf, undefinedAtZerosOf, exprValue, mul_zero, add_zero]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hpval]
    simp [Function.update]
    ring

/-- The nonintegral shift `k(1)=1/2` is allowed with positive reciprocal bases. -/
noncomputable def arbitraryShiftSineSample (v : String) : ℂ := if v = "e" then ((Real.pi / 4 : ℝ) : ℂ) else 1

theorem rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut_instance :
    let r := rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P arbitraryShiftSineSample c) ∧
    DefinedWithPowers I P (Function.update arbitraryShiftSineSample "x" 0)
      (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  norm_num [rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingWithArbitraryShiftOffCut, rubi04_03_01_03Rule004CscPowerTimesPowerOfLinearInTanRewritingAwayFromBranchCuts, arbitraryShiftSineSample, undefinedOnBranchCutsOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, ComplexFunctions.csc, ComplexFunctions.sec, Complex.mem_slitPlane_iff, Complex.mul_re,
    Complex.inv_re, Complex.normSq_apply, ← Complex.ofReal_div, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_tan]

end OSR.Rubi

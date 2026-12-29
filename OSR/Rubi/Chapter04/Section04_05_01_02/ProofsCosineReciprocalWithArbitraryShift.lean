module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_01_02.StatedOffCutFactor
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.LocallyConstantTrigonometric
import OSR.Toolkit.PowerSubstitution
import OSR.Rubi.Chapter04.Section04_05_01_02.ProofsOffCutFactor
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LocallyConstantSlope

@[expose] public section

/-! # Reciprocal trigonometric powers with an arbitrary branch shift -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- For reciprocal bases off the slit, the extracted factor is 1 at every shift. -/
def rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut : CalculusRule :=
  { rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts with
    id := "integration.rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut"
  legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.1.2 (d sec)^n (a+b sec)^m:85"
    conditions := [.eq (.fn "k" (.args [(.var "m")])) (.fn "k" (.args [(.var "m")])), .ne (.var "d") (.int 0), .ne (.var "f") (.int 0)] }

noncomputable def rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.heads : List HeadSemantics := []

theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x"
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.conditions rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.body rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.offCutComplex := by
  refine branchCutsAreThin_of_varying_bases fun env hc t t0 hF e he => ?_
  have hc' := hc
  have L := InterpretationLaws.complexWithHeads E
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut] at hc'
  simp only [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut, rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts, List.mem_cons, List.not_mem_nil, or_false] at he
  obtain rfl := he
  have hsec := hF.mono fun v hv => by
    slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut] at hv
    slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hv
    exact L.fn.sec_of _ (right_ne_zero_of_mul (L.pow.ne_zero _ _ hv.1))
  exact ⟨hsec.mono fun v hv => by
      slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut]
      exact ⟨hv, hc'.2.1⟩,
    ((hasNonzeroDerivativeNear_secant (E := E) (t := t) (a := env "e")
      (b := env "f") hc'.2.2 hsec).const_mul (c := (env "d")⁻¹)
      (inv_ne_zero hc'.2.1)).congr fun v => by
      slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut]
      ring⟩

set_option maxHeartbeats 800000 in
theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.heads rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning, rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut.heads])
    rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut_branch_cuts_thin_complex (.inl rfl) fun E => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hN => ?_
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut] at hc
  have near := hN.mono fun x hB => by
    obtain ⟨hF, hvsl⟩ := termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf E _ _ _
      ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hB)
    slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut] at hF
    slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts] at hF
    let z := env "e" + env "f" * x
    have hv : I.fn .sec (z) * (env "d")⁻¹ = (env "d" * I.cos (z))⁻¹ := by
      rw [L.fn.sec_eq, mul_inv_rev]
    have hd : P.powDefined (env "d" * I.cos (z)) (env "m") := hF.1
    have hc0 := left_ne_zero_of_mul (L.pow.ne_zero _ _ hd)
    have hs : I.fn .sec z * (env "d")⁻¹ ∈ Complex.slitPlane := by
      slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut] at hvsl
      exact hvsl
    rw [hv] at hs
    have hu := inv_mem_slitPlane hs
    rw [inv_inv] at hu
    let K := I.ext.fn "k" [env "m"]
    let e := env "m" + -1 * K
    have du : P.powDefined (env "d" * I.cos z) e := Or.inl hu
    have dv : P.powDefined (env "d" * I.cos z)⁻¹ e := Or.inl hs
    have J := PowerIdentities.complexWithHeads E
    obtain ⟨dn, en⟩ := J.inv _ _ hd
    obtain ⟨dp, ep⟩ := J.inv _ _ (L.pow_neg_defined hd)
    obtain ⟨_, ef⟩ := J.inv _ _ (L.pow_neg_defined du)
    simp only [neg_neg] at dp ep ef
    rw [L.pow_neg hd] at ep
    rw [L.pow_neg du] at ef
    have hpval : (P.pow (env "d" * I.cos z)⁻¹ (env "m"))⁻¹ = P.pow (env "d" * I.cos z) (env "m") := by rw [ep, inv_inv]
    have hfac : P.pow (env "d" * I.cos z) e * P.pow (env "d" * I.cos z)⁻¹ e = 1 := by rw [ef, mul_inv_cancel₀ (L.pow_ne du)]
    rw [← hv] at dv dn en dp hpval hfac
    have hv0 := inv_ne_zero (L.pow.ne_zero _ _ hd)
    rw [← hv] at hv0
    exact And.intro hF (And.intro hc0 (And.intro hv0 (And.intro du (And.intro dv
      (And.intro dp (And.intro dn (And.intro (L.pow_ne dp) (And.intro hpval (And.intro en hfac)))))))))

  simp only [AllIntegrandsDefined, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut]
  slope_values [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts]
  simp only [undefinedOnBranchCutsOf, undefinedAtZerosOf, exprValue, mul_zero, add_zero]
  obtain ⟨hF, hc0, hv0, du, dv, dp, dn, h0, hpval, hnval, hfac⟩ := near.self_of_nhds
  have hcos : I.cos (env "e" + env "f" * t) ≠ 0 := right_ne_zero_of_mul (L.pow.ne_zero _ _ hF.1)
  have hdom := L.fn.sec_of _ hcos
  simp only [neg_one_mul] at *
  dsimp only [I] at du dv dp dn h0 hpval hnval hfac
  refine ⟨?_, ?_, ?_, ?_⟩
  · tauto
  · tauto
  · exact (hasDerivAt_const t (1 : ℂ)).congr_of_eventuallyEq
      (near.mono fun _ ⟨_, _, _, _, _, _, _, _, _, _, h⟩ => h)
  · rw [hfac, one_mul]
    rw [hnval]
    simp [Function.update]

/-- The nonintegral shift `k(1)=1/2` is allowed with positive reciprocal bases. -/
noncomputable def arbitraryShiftCosineSample (v : String) : ℂ := if v = "e" then ((0 : ℝ) : ℂ) else 1

theorem rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut_instance :
    let r := rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with
      fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P arbitraryShiftCosineSample c) ∧
    DefinedWithPowers I P (Function.update arbitraryShiftCosineSample "x" 0)
      (undefinedOnBranchCutsOf r.body r.offCutComplex) := by
  norm_num [rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingWithArbitraryShiftOffCut, rubi04_05_01_02Rule086CosPowerTimesPowerOfLinearInSecRewritingAwayFromBranchCuts, arbitraryShiftCosineSample, undefinedOnBranchCutsOf,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex,
    FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads, Function.update,
    DefinedArgumentsWithPowers, evalArgumentsWithPowers, ComplexFunctions.csc, ComplexFunctions.sec, Complex.mem_slitPlane_iff, Complex.mul_re,
    Complex.inv_re, Complex.normSq_apply, ← Complex.ofReal_div, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_tan]

end OSR.Rubi

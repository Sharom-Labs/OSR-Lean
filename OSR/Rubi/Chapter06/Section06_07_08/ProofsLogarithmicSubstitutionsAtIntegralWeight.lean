module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter06.Section06_07_08.StatedRules001To054
public import OSR.Toolkit.PowerWeight
import Mathlib.Tactic.Linter.Style
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.DefinedPowerWeight
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.QuotientRoot
import OSR.Toolkit.RootLeaves

@[expose] public section
noncomputable section

/-! # Logarithmic substitutions with an integral Jacobian weight

For `y = c x^n`, the written prefactor contains `y^r`, where `r = 1/n` or
`r = (m+1)/n`. If `r` is integral, `y^r` is differentiable even on the
negative real axis. The proof does not differentiate `log y`: it is read only
as a value in the integrand. Thus the cut for `log y` need not be removed.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

private theorem Section06_07_08.weight_defined {E : HeadInterpretation ℂ} {r : ℂ}
    (hr : ∃ z : ℤ, r = z) (u : ℂ)
    (hu : (FieldInterpretation.complex.withHeadInterpretation E).lnDefined u) :
    (PowerExtension.complexWithHeads E).powDefined u r := by
  obtain ⟨z, rfl⟩ := hr
  exact (PowerDerivativeLaws.complexWithHeads E).int_defined u z hu

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule013PowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule014PowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule025XPowerTimesPowerOfSinhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule026XPowerTimesPowerOfCoshOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule033PowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule034PowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule037XPowerTimesPowerOfTanhOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule038XPowerTimesPowerOfCothOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule043PowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.int 1) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule044PowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .one (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (by decide) (by decide), ?_⟩)
    (fun _ h => h) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.int 1) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule049XPowerTimesPowerOfSechOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

/-- Keep the written substitution on the logarithm cut when its Jacobian weight is integral. -/
def rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight : CalculusRule :=
  { rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution with
    id := "integration.rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight"
    conditions := rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.conditions ++ [.int (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n"))]
    offCutComplex := [] }

noncomputable def rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads : List HeadSemantics :=
  rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads

theorem rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads
      rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.heads, AllHeadsHaveMeaning, rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitution.heads], fun E _ => ?_⟩
  let K := PowerDerivativeLaws.complexWithHeads E
  show SubstitutionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) "x" rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.conditions
    rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.body rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.result
    rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.integrals rubi06_07_08Rule050XPowerTimesPowerOfCschOfLinearInLogOfXPowerSubstitutionAtIntegralJacobianWeight.substs
  refine LogarithmicWeightSubstitution.power_of_weight_defined K (PowerAlgebraLaws.complex_with_heads E) (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") (by decide) (by decide) (by decide) (by decide)
    (by decide) (fun env hc => ⟨_, _, _, .pow (e₀ := "e") (m₀ := "m") (x := "x") (N := "I1") (c₀ := "c") (n₀ := "n") K
      (evalWithPowers_ne_zero_of_condition (e := .var "e") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 0) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "c") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 1) rfl))))
      (evalWithPowers_ne_zero_of_condition (e := .var "n") (hc _ (List.mem_append_left _ (List.mem_of_getElem? (i := 2) rfl))))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_⟩)
    (fun _ h => h.2) (by decide) fun _ _ hv hl => .pow
    (.app1 _ (.app2 _ (.var (hv _ (by decide))) (.app2 _ (.var (hv _ (by decide)))
      (.app2 _ (.var (hv _ (by decide))) hl)))) (.var (hv _ (by decide))) (by decide)
  apply Section06_07_08.weight_defined
  have hi := exists_int_eq_of_int_condition (hc _ (List.mem_append_right _ (List.mem_singleton_self _)))
  change ∃ z : ℤ, evalWithPowers _ _ env (.app2 .mul (.app2 .add (.var "m") (.int 1)) (inverseVar "n")) = z at hi
  simpa only [evalWithPowers_mul, evalWithPowers_int, evalWithPowers_add, evalWithPowers_inv K,
    evalWithPowers_var, Int.cast_one, one_mul] using hi

end OSR.Rubi

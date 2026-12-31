module

public import OSR.FractionalPower.PrincipalValues.Transfer
public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Extract a stationary radical weight without changing the source

At zero quadratic slope the source's radical denominator is constant.
The source itself guarantees that the constant root exists and is nonzero.
This works for either square-root order of the remaining quartic.
-/

namespace OSR.Toolkit.StationaryRadicalWeight

open OSR.Calculus OSR.FractionalPower

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev root (Q : Expr) := Expr.app2 .root Q (z 2)
abbrev inv (Q : Expr) := Expr.pow Q (z (-1))
abbrev d := v "d"
abbrev e := v "e"
abbrev weight := add d (mul e (.pow (v "x") (z 2)))
abbrev source (Q : Expr) (inverse : Bool) :=
  if inverse then mul (z 1) (inv (mul (root weight) (root Q))) else mul (root Q) (inv (root weight))
abbrev residual (Q : Expr) (inverse : Bool) := if inverse then inv (root Q) else root Q
abbrev result := mul (inv (root d)) (v "I1")
abbrev conditions : List Condition := [.eq e (z 0)]

/-- At a regular source point the stationary radical can be pulled out in either order. -/
theorem extract {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (Q : Expr) (inverse : Bool) :
    ReductionHoldsForAllExponents I P "x" conditions (source Q inverse) result [("I1", residual Q inverse)] := by
  refine L.reductionHolds_of_linear_combination rfl fun env hc t ht => ?_
  have he : env "e" = 0 := by simpa [conditions, AllConditionsHold, ConditionHolds, TermIsDefined, e, z, v, exprValue] using hc
  let ρ := Function.update env "x" t
  have hw : exprValue I P ρ (root weight) = I.root (env "d") 2 := by
    simp [weight, root, add, mul, d, e, z, v, ρ, exprValue, Function.update, he]
  have hz : TermIsDefined I P ρ (root weight) ↔ I.rootDefined (env "d") 2 := by
    simp [weight, root, add, mul, d, e, z, v, ρ, TermIsDefined, Expr.closed, exprValue, Function.update, he]
  cases inverse
  · have hd : I.rootDefined (env "d") 2 ∧ I.root (env "d") 2 ≠ 0 := by
      have h := ht.2
      change TermIsDefined I P ρ (inv (root weight)) at h
      have h' : TermIsDefined I P ρ (root weight) ∧ exprValue I P ρ (root weight) ≠ 0 := by
        simpa only [inv, z, TermIsDefined, Expr.closed, Int.reduceLT, Int.reduceNeg, true_and, true_implies] using h
      exact ⟨hz.mp h'.1, hw ▸ h'.2⟩
    refine ⟨⟨ht.1, trivial⟩, ?_, ?_⟩
    · simpa [result, d, inv, root, mul, v, z, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] using hd
    · simp only [result, source, residual, inv, mul, v, z, exprValue, Bool.false_eq_true, ite_false,
        assignmentWithIntegrals, List.map_cons, List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : "d" ≠ "I1"), hw, zpow_neg_one]
      simp [Function.update, he, mul_comm]
  · have hp := ht.2
    have hp' : (TermIsDefined I P ρ (root weight) ∧ TermIsDefined I P ρ (root Q)) ∧
        exprValue I P ρ (mul (root weight) (root Q)) ≠ 0 := by
      simpa [inv, z, TermIsDefined, Expr.closed] using hp
    have hn : I.root (env "d") 2 * exprValue I P ρ (root Q) ≠ 0 := by
      have hm : exprValue I P ρ (mul (root weight) (root Q)) =
          exprValue I P ρ (root weight) * exprValue I P ρ (root Q) := rfl
      have h := hp'.2
      rwa [hm, hw] at h
    obtain ⟨hd, hq⟩ := mul_ne_zero_iff.mp hn
    refine ⟨⟨?_, trivial⟩, ?_, ?_⟩
    · simpa [residual, inv, z, TermIsDefined, Expr.closed] using And.intro hp'.1.2 hq
    · simpa [result, d, inv, root, mul, v, z, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed] using
        And.intro (hz.mp hp'.1.1) hd
    · simp only [result, source, residual, inv, mul, v, z, exprValue, ite_true,
        assignmentWithIntegrals, List.map_cons, List.map_nil, Function.update_self,
        Function.update_of_ne (by decide : "d" ≠ "I1"), hw, zpow_neg_one, Int.cast_one, one_mul]
      simp [Function.update, he, mul_inv_rev, mul_comm]

/-- A reduction to the unweighted quartic radical, with no constant elliptic scale. -/
def chart (r : CalculusRule) (id : String) (Q : Expr) (inverse : Bool) : CalculusRule :=
  { r with
    id := id
    shape := .antiderivRec
    conditions := conditions
    result := result
    integrals := [("I1", residual Q inverse)]
    offCutReal := []
    offCutComplex := [] }

/-- The real variant needs no sign condition beyond the unchanged source domain. -/
theorem chart_holds_real {r : CalculusRule} {id : String} {Q : Expr} {inverse : Bool}
    (hx : r.x = "x") (hf : r.body = source Q inverse) :
    (chart r id Q inverse).HoldsForAllExponents .real := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts_real
  simpa only [CalculusRule.HoldsOffAllCuts, chart, hx, hf] using extract InterpretationLaws.real Q inverse

/-- The same reduction applies to principal complex roots where the written source has value. -/
theorem chart_holds_complex {r : CalculusRule} {id : String} {Q : Expr} {inverse : Bool}
    (hx : r.x = "x") (hf : r.body = source Q inverse)
    (hc : (chart r id Q inverse).hasNoConstantBases = true) :
    (chart r id Q inverse).HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts hc
  simpa only [CalculusRule.HoldsOffAllCuts, chart, hx, hf] using extract InterpretationLaws.complex Q inverse

end OSR.Toolkit.StationaryRadicalWeight

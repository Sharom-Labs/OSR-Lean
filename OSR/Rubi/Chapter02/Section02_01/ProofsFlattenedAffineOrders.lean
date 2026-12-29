module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.Comparison
public import OSR.Rubi.Chapter02.Section02_01.StatedUnreleasedRule014AndVersion4_16Rule011
import OSR.FractionalPower.PrincipalValues.ExponentialBases
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter02.Section02_01.ProofsRule006AndUnreleasedRule014
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.FlattenedAffinePowerDomain
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Flatten a nested affine power without excluding integral outer orders -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

/-- The flattened power has a value off the original affine-base cut for every order. -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut : CalculusRule :=
  { rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting with
    id := "integration.rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut"
    legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
    conditions := [.ne (.var "e") (.int 0)] }

def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.heads : List HeadSemantics := []

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut_holds_complex :
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.heads], fun E _ => ⟨branchCutsAreThin_of_moves (by decide), ?_⟩⟩
  let O := IsRestrictionOffBranchCuts.complex E rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting.body rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.offCutComplex
  refine rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    ⟨O.val, fun env h => ⟨(O.dom env h).1, by simp⟩⟩ fun env _ v h => ?_
  have hb := (O.dom _ h).2 (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting])
  simpa [evalWithPowers] using (hb.1.2 _).1

/-- A parameter guard guarantees the flattened power has a value even on the affine-base cut. -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder : CalculusRule :=
  { rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting with
    id := "integration.rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder"
    legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
    offCutComplex := []
    conditions := [.or (.nint (.app2 .mul (.var "k") (.pow (.int 2) (.int (-1))))) (.int (.app2 .mul (.var "k") (.var "m")))] }

def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.heads : List HeadSemantics := []

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder_holds_real :
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.heads], fun E _ => ?_⟩
  refine rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (.real E (by simp)) fun env hcs v h => ?_
  have K := PowerDerivativeLaws.realWithHeads E
  simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, K.pow_neg_one] at hcs
  simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers] at h
  exact pos_or_ne_zero_of_pow_pow_defined_real h.1.1 h.1.2 hcs

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder_holds_complex :
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.heads .complex := OSR.FractionalPower.holdsForAllExponentsWithHeads_of_doubled_exponents ["F"] ["g"] (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.heads], fun E _ => ?_⟩
  refine rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    ⟨fun _ => rfl, fun _ h => ⟨h, by simp⟩⟩ fun env hcs v h => ?_
  have K := PowerDerivativeLaws.complexWithHeads E
  simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, K.pow_neg_one] at hcs
  simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers] at h
  exact pow_defined_flattened_affine_complex h.1.1 h.1.2 hcs

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "d" then 1 else if k = "k" then 2
      else if k = "m" then -1 else 1
    let E : HeadInterpretation ℂ := { (HeadInterpretation.none (α := ℂ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.conditions ∧ TermIsDefined I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut.body := by
  norm_num [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingAllOrdersOffBaseCut, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    Complex.mem_slitPlane_iff, Real.rpow_intCast, Real.rpow_two, Complex.cpow_intCast, Complex.cpow_two,
    Real.one_rpow, Complex.one_cpow, intValue?_eq_some_iff]

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "d" then -1 else if k = "k" then 2
      else if k = "m" then -1 else 1
    let E : HeadInterpretation ℝ := { (HeadInterpretation.none (α := ℝ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.conditions ∧ TermIsDefined I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.body := by
  norm_num [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    Complex.mem_slitPlane_iff, Real.rpow_intCast, Real.rpow_two, Complex.cpow_intCast, Complex.cpow_two,
    Real.one_rpow, Complex.one_cpow, intValue?_eq_some_iff]
  exact ⟨.inr ⟨-2, by norm_num⟩, ⟨2, by norm_num⟩⟩

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "d" then -1 else if k = "k" then 2
      else if k = "m" then -1 else 1
    let E : HeadInterpretation ℂ := { (HeadInterpretation.none (α := ℂ)) with fn := fun _ _ => 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    AllConditionsHold I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.conditions ∧ TermIsDefined I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder.body := by
  norm_num [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingDefinedFlattenedOrder, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers, TermIsDefined,
    evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation,
    PowerExtension.complexWithHeads, PowerExtension.complex, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    Complex.mem_slitPlane_iff, Real.rpow_intCast, Real.rpow_two, Complex.cpow_intCast, Complex.cpow_two,
    Real.one_rpow, Complex.one_cpow, intValue?_eq_some_iff]
  exact ⟨.inr ⟨-2, by norm_num⟩, ⟨2, by norm_num⟩⟩

/-- The flattened power must have a value at every point of the written real source. -/
def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening : CalculusRule := { rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting with
  id := "integration.rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening"
  legacyId := some "rubi:2 Exponentials/2.1 (c+d x)^m (a+b (F^(g (e+f x)))^n)^p:14"
  offCutComplex := []
  conditions := [.or (.int (.app2 .mul (.var "k") (.var "m"))) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.int 0) (.app2 .mul (.pow (.pow (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.var "k")) (.var "m")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.pow (.var "F") (.app2 .mul (.var "g") (.app2 .add (.var "v0") (.app2 .mul (.var "v1") (.var "x"))))) (.var "n")))) (.var "p"))))), (.int 0)]) (.args []))] }

noncomputable def rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening_holds_real :
    rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.HoldsForAllExponentsWithHeads rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.heads, Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.heads]) _ rfl
  refine rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (.real E (by simp)) fun env hcs v h => ?_
  have hcond := hcs _ List.mem_cons_self
  have hbase : 0 < env "d" + env "e" * v ∨ env "d" + env "e" * v ≠ 0 ∧ ∃ k : ℤ, env "k" = k := by
    simpa [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers, PowerExtension.realWithHeads] using h.1.1
  simp only [ConditionHoldsWithPowers, evalWithPowers, evalBodiesAsFunctionsWithPowers,
    FieldInterpretation.withHeadInterpretation] at hcond
  rcases hcond with hi | ha
  · obtain ⟨_, j, hj⟩ := hi
    exact .inr ⟨hbase.elim ne_of_gt And.left, j, (intValue?_eq_some_iff _ _).mp hj⟩
  · have hpos := (hA _ _).1 ha.2.2
    obtain ⟨r, hr, he⟩ := hpos v (by simpa [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening,
      rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, DefinedWithPowers, evalWithPowers] using h) trivial
    have he' : env "d" + env "e" * v = r := by simpa [evalWithPowers] using he
    exact .inl (he'.symm ▸ hr)

/-- The other source factor forces `1+x>0`: it admits a flattened half-power. -/
example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "a" then -1
      else if k = "F" ∨ k = "k" then 2 else if k = "m" then 1/4 else if k = "p" then 1/2 else 1
    let E : HeadInterpretation ℝ := HeadInterpretation.ofList [(⟨"osr1", "above"⟩, Heads.differByPositiveRealMeaning)]
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.conditions ∧ TermIsDefined I P env rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening.body := by
  norm_num [rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewritingWithSourceDefinedFlattening, rubi02_01UnreleasedRule014LinearPowerTimesPowerOfBinomialInExpRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, evalWithPowers, DefinedWithPowers, exprValue, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, evalBodiesAsFunctionsWithPowers, DefinedSomewhereWithPowers, Expr.args, HeadInterpretation.ofList,
    Heads.differByPositiveRealMeaning, lookupMeaning, intValue?_eq_some_iff]
  right
  refine ⟨⟨0, by norm_num⟩, ?_⟩
  intro v _ _ _ hp
  rcases hp with h | ⟨_, j, hj⟩
  · simpa [Real.one_lt_rpow_iff_of_pos (by norm_num : (0 : ℝ) < 2)] using h
  · have hi : (1 : ℤ) = 2 * j := by exact_mod_cast (show (1 : ℝ) = 2 * (j : ℝ) by linarith)
    omega

end OSR.Rubi

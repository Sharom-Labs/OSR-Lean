module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_03_01.StatedRules003To057AndUnreleasedRule066AndVersion4_16Rules007To011
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientOfRoots
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # The positive scale does not wrap a complex binomial

The identity uses the principal logarithm of the source base.
Multiplication by a positive real keeps its argument unchanged,
so the split order can have any complex value.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem positive_scale_cpow (a : ℝ) (ha : 0 < a) (z p : ℂ) (hz : z ≠ 0) :
    ((a : ℂ) * z)^p = (a : ℂ)^p * z^p := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha0 hz), Complex.cpow_def_of_ne_zero ha0,
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul ha hz, Complex.ofReal_log ha.le, ← Complex.exp_add]
  ring_nf

private theorem positive_scale_split (a : ℝ) (ha : 0 < a) (z m k : ℂ) (hz : z ≠ 0) :
    (a : ℂ)^k * ((a : ℂ)*z)^(m + -k) * (z^(m + -k))⁻¹ = (a : ℂ)^m := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [positive_scale_cpow a ha z _ hz, ← mul_assoc, ← Complex.cpow_add _ _ ha0]
  rw [show k + (m + -k) = m by ring]
  field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hz)]

private theorem positive_scale_slit (a : ℝ) (ha : 0 < a) (z : ℂ) :
    (a : ℂ) * z ∈ Complex.slitPlane ↔ z ∈ Complex.slitPlane := by
  simp [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, ha, ha.ne',
    mul_pos_iff_of_pos_left]

/-- The positive real scale permits noninteger split orders without changing the formula. -/
def rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale : CalculusRule :=
  { rubi01_01_03_01Rule045BinomialPowerRewriting with
    id := "integration.rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale"
    legacyId := rubi01_01_03_01Rule045BinomialPowerRewriting.legacyId
    offCutComplex := []
    conditions := [.gt (.var "a") (.int 0), .nint (.var "p"), .defined (.fn "k" (.args [.var "p"]))], }

noncomputable def rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.heads : List HeadSemantics :=
  rubi01_01_03_01Rule045BinomialPowerRewriting.heads

theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale_holds_complex :
    rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.HoldsForAllExponentsWithHeads
      rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine ⟨by simp [AllHeadsHaveMeaning,
    rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.heads,
    rubi01_01_03_01Rule045BinomialPowerRewriting.heads], fun E _ => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale,
    rubi01_01_03_01Rule045BinomialPowerRewriting, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    IsDifferentiableTerm, List.map_cons, List.map_nil] at hc ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = k at *
  obtain ⟨ha, hp, hk⟩ := hc
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ a = r := ⟨a.re, ha.2.2, Complex.ext rfl ha.2.1⟩
  refine ⟨(r : ℂ)^p, .of_forall fun x hF => ?_⟩
  simp only [PowerExtension.complexWithHeads, PowerExtension.complex, neg_mul, one_mul] at hF ⊢
  generalize x ^ n = y at *
  obtain ⟨hx, hU⟩ := hF
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have eq : (r : ℂ) + b*y = (r : ℂ) * (1+b*y*(r : ℂ)⁻¹) := by
    field_simp
  have hUS := hU.resolve_right (fun h => hp h.2)
  rw [eq] at hUS ⊢
  have hV := (positive_scale_slit r hr _).1 hUS
  have hV0 := Complex.slitPlane_ne_zero hV
  have hrS := Complex.ofReal_mem_slitPlane.mpr hr
  have hVk : (1+b*y*(r : ℂ)⁻¹) ^ (p + -k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hV0)
  refine ⟨⟨⟨hx, hr0⟩, Or.inl hV⟩, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact Or.inl hrS | exact Or.inl hUS | exact Or.inl hV
  · exact positive_scale_split r hr _ p k hV0
  · exact (positive_scale_cpow r hr _ p hV0).symm

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else if s = "p" then 1/2 else 1
    (∀ c ∈ rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale.body := by
  norm_num [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScale, rubi01_01_03_01Rule045BinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]
  all_goals exact one_half_ne_int

/-- Off the cut of the written binomial, a positive scale permits arbitrary source and split orders. -/
def rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart : CalculusRule :=
  { rubi01_01_03_01Rule045BinomialPowerRewriting with
    id := "integration.rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart"
    legacyId := rubi01_01_03_01Rule045BinomialPowerRewriting.legacyId
    offCutComplex := [(.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))]
    conditions := [.gt (.var "a") (.int 0), .ne (.var "n") (.int 0), .defined (.fn "k" (.args [.var "p"]))], }

noncomputable def rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.heads : List HeadSemantics :=
  rubi01_01_03_01Rule045BinomialPowerRewriting.heads

theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart_holds_complex :
    rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.HoldsForAllExponentsWithHeads
      rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.heads .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩ (by simp [AllHeadsHaveMeaning,
    rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.heads,
    rubi01_01_03_01Rule045BinomialPowerRewriting.heads]) (fun E => ?_) (.inl rfl) fun E => ?_
  · refine branchCutsAreThin_binomial (by decide) (by decide) (by decide) (by decide) fun env hc => ?_
    have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    simp only [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart] at hc
    read_rule at hc
    exact ⟨hc.2.1, mem_slitPlane_of_pos hc.1⟩
  have L := InterpretationLaws.complexWithHeads E
  refine L.reduction_holds_of_factor_values (by decide) fun env hc t _ => ?_
  simp only [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart,
    rubi01_01_03_01Rule045BinomialPowerRewriting, AllConditionsHold, ConditionHolds,
    ConditionHoldsWithPowers, AllIntegrandsDefined, TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers,
    evalArgumentsWithPowers, DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false,
    Bool.and_true, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero, neg_eq_zero,
    IsDifferentiableTerm, List.map_cons, List.map_nil] at hc
  obtain ⟨ha, -, hk⟩ := hc
  have haeq : env "a" = (env "a").re := Complex.ext rfl ha.2.1
  let r := (env "a").re
  have hr : 0 < r := ha.2.2
  refine ⟨(r : ℂ) ^ env "p", .of_forall fun x hF => ?_⟩
  have h := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1
    ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF)
  have hU := (h.2 (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (by simp)).2
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hU
  have h := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h.1
  simp only [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart,
    rubi01_01_03_01Rule045BinomialPowerRewriting, undefinedAtZerosOf] at h ⊢
  have heq (F : Expr) (es : List Expr) : exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x) (undefinedOnBranchCutsOf F es) =
      exprValue (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" x) F := by
    simp only [← (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  rw [heq]
  read_rule at h hU ⊢
  rw [haeq] at hU ⊢
  change (r : ℂ) + _ ∈ Complex.slitPlane at hU
  simp only [PowerExtension.complexWithHeads, PowerExtension.complex, neg_mul, one_mul] at h hU ⊢
  generalize env "b" = b, env "p" = p at *
  generalize (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "k" [p] = k at *
  generalize x ^ env "n" = y at *
  have hx : (PowerExtension.complexWithHeads E).powDefined x (env "n") := h.1
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have eq : (r : ℂ) + b*y = (r : ℂ) * (1+b*y*(r : ℂ)⁻¹) := by
    field_simp
  rw [eq] at hU ⊢
  have hV := (positive_scale_slit r hr _).1 hU
  have hV0 := Complex.slitPlane_ne_zero hV
  have hrS := Complex.ofReal_mem_slitPlane.mpr hr
  have hVk : (1+b*y*(r : ℂ)⁻¹) ^ (p + -k) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hV0)
  refine ⟨⟨⟨hx, hr0⟩, Or.inl hV⟩, ?_, ?_, ?_⟩
  · repeat' apply And.intro
    all_goals first | assumption | exact Or.inl hrS | exact Or.inr (Or.inl hU) | exact Or.inr (Or.inl hV)
  · exact positive_scale_split r hr _ p k hV0
  · exact (positive_scale_cpow r hr _ p hV0).symm

/-- A nonempty source chart for the wider rule. -/
theorem rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart_instance_complex :
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 1 / 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "a" then 2 else 1
    (∀ c ∈ rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 1) rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart.body := by
  norm_num [rubi01_01_03_01Rule045BinomialPowerRewritingWithPositiveScaleOnBinomialChart, rubi01_01_03_01Rule045BinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, PowerExtension.complex, FieldInterpretation.withHeadInterpretation, DefinedArgumentsWithPowers, evalArgumentsWithPowers, Function.update, intValue?_eq_some_iff, Complex.one_cpow, Complex.cpow_ofNat, Complex.mem_slitPlane_iff]

end OSR.Rubi

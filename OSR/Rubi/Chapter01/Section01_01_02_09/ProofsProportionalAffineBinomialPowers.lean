module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedRules001To027WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.ProportionalAffinePowers
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-!
# Merge two proportional affine powers on the domain of the original binomial product

Choose the base supporting both exponents; retain the powered quotient as a factor. Its derivative
vanishes by the determinant equation, including when both affine functions are constant.
-/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace ProportionalAffineBinomialPowers
open OSR.Toolkit.ProportionalAffinePowers

abbrev v := Expr.var
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (u : Expr) := Expr.pow u (.int (-1))
abbrev affine (a b : String) := add (v a) (mul (v b) (v "x"))
abbrev firstAffine := affine "d" "e"
abbrev secondAffine := affine "f" "g"
abbrev quadratic := add (v "a") (mul (v "c") (.pow (v "x") (.int 2)))

def factor (u w j : Expr) := mul (.pow w j) (inv (.pow u j))
def residual (u : Expr) := mul (.pow u (add (v "m") (v "n"))) (.pow quadratic (v "p"))

def dependent : Condition := .eq (add (mul (v "e") (v "f")) (mul (mul (.int (-1)) (v "d")) (v "g"))) (.int 0)

private def rewrite (forward : Bool) : CalculusRule :=
  { rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
    result := mul (if forward then factor firstAffine secondAffine (v "n") else factor secondAffine firstAffine (v "m")) (v "I1")
    integrals := [("I1", residual (if forward then firstAffine else secondAffine))]
    conditions := [dependent, if forward then .or (.nint (v "m")) (.int (v "n")) else .or (.nint (v "n")) (.int (v "m"))] }

private theorem rewrite_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (M : CanMerge I P) (forward : Bool) :
    ReductionHoldsForAllExponents I P "x" (rewrite forward).conditions (rewrite forward).body
      (rewrite forward).result (rewrite forward).integrals := by
  cases forward
  · refine InterpretationLaws.reduction_holds_of_factor_values L (by decide) fun env hc t hF => ?_
    simp only [rewrite, dependent, factor, residual, ite_false, Bool.false_eq_true,
      rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or] at ⊢
    have hdet : env "g" * env "d" = env "f" * env "e" := by linear_combination -hc.1
    obtain ⟨K, hK⟩ := merge_factor L M hdet hc.2 hF.1.2 hF.1.1
    refine ⟨K, hK.mono fun x hx h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx (P.pow (env "a" + env "c" * x ^ 2) (env "p")) h.1.2 h.1.1
    rw [add_comm (env "m") (env "n")]
    exact ⟨⟨h1, h.2⟩, ⟨h.1.1, h2, h3⟩, h4, by rw [mul_comm (P.pow (env "d" + env "e" * x) (env "m"))]; exact h5⟩
  · refine InterpretationLaws.reduction_holds_of_factor_values L (by decide) fun env hc t hF => ?_
    simp only [rewrite, dependent, factor, residual, ite_true,
      rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting] at hc hF ⊢
    read_rule at hc hF ⊢
    simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or] at ⊢
    have hdet : env "e" * env "f" = env "d" * env "g" := by linear_combination hc.1
    obtain ⟨K, hK⟩ := merge_factor L M hdet hc.2 hF.1.1 hF.1.2
    refine ⟨K, hK.mono fun x hx h => ?_⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hx _ h.1.1 h.1.2
    exact ⟨⟨h1, h.2⟩, ⟨h.1.2, h2, h3⟩, h4, h5⟩

end ProportionalAffineBinomialPowers

open ProportionalAffineBinomialPowers OSR.Toolkit.ProportionalAffinePowers

/-- Merge the affine powers on the first base, retaining the locally constant quotient. -/
def rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase : CalculusRule where
  id := "integration.rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:86"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := mul (factor firstAffine secondAffine (v "n")) (v "I1")
  integrals := [("I1", residual firstAffine)]
  independent := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .or (.nint (.var "m")) (.int (.var "n"))]
  priority := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.1.2.9 #86: merge proportional powers on the first base"
  provenance := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

theorem rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase_holds_real : rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real merge_real true

example :
    let env : String → ℝ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" ∨ k = "a" then 1 else if k = "f" then 2 else 0
    AllConditionsHold .real .real env rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.body := by
  norm_num [rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase, rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  left
  intro j h
  have hj : (1 : ℝ) = (j : ℝ) * 2 := by linear_combination 2*h
  have hj' : (1 : ℤ) = j * 2 := by exact_mod_cast hj
  omega

theorem rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase_holds_complex : rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex merge_complex true

example :
    let env : String → ℂ := fun k => if k = "m" ∨ k = "n" then 1/2 else if k = "d" ∨ k = "a" then 1 else if k = "f" then 2 else 0
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase.body := by
  norm_num [rubi01_01_02_09Rule002MergeProportionalPowersOnFirstBase, rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  left
  intro j h
  have hj : (1 : ℂ) = (j : ℂ) * 2 := by linear_combination 2*h
  have hj' : (1 : ℤ) = j * 2 := by exact_mod_cast hj
  omega


/-- Merge the affine powers on the second base, retaining the locally constant quotient. -/
def rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase : CalculusRule where
  id := "integration.rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase"; legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.9 (c+d x)^m (e+f x)^n (a+b x^2)^p:86"
  shape := .antiderivRec; x := "x"
  body := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.body
  result := mul (factor secondAffine firstAffine (v "m")) (v "I1")
  integrals := [("I1", residual secondAffine)]
  independent := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.independent
  conditions := [.eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "d")) (.var "g"))) (.int 0),
    .or (.nint (.var "n")) (.int (.var "m"))]
  priority := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.priority
  description := "RUBI 1.1.2.9 #86: merge proportional powers on the second base"
  provenance := rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting.provenance

theorem rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase_holds_real : rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.HoldsForAllExponents .real :=
  rewrite_holds InterpretationLaws.real merge_real false

example :
    let env : String → ℝ := fun k => if k = "n" then 1/2 else if k = "d" then -1 else if k = "f" ∨ k = "m" ∨ k = "a" then 1 else 0
    AllConditionsHold .real .real env rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.conditions ∧
      TermIsDefined .real .real env rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.body := by
  norm_num [rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase, rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.real,
    PowerExtension.real, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨Or.inr ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

theorem rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase_holds_complex : rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rewrite_holds InterpretationLaws.complex merge_complex false

example :
    let env : String → ℂ := fun k => if k = "n" then 1/2 else if k = "d" then -1 else if k = "f" ∨ k = "m" ∨ k = "a" then 1 else 0
    AllConditionsHold .complex .complex env rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.conditions ∧
      TermIsDefined .complex .complex env rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase.body := by
  norm_num [rubi01_01_02_09Rule002MergeProportionalPowersOnSecondBase, rubi01_01_02_09Rule002TwoLinearPowersTimesQuadraticBinomialPowerRewriting, dependent, AllConditionsHold, ConditionHolds,
    TermIsDefined, DefinedWithPowers, evalWithPowers, exprValue, FieldInterpretation.complex,
    PowerExtension.complex, Complex.mem_slitPlane_iff, Complex.div_re, Complex.div_im]
  exact ⟨Or.inr ⟨1, by norm_num⟩, ⟨1, by norm_num⟩⟩

end OSR.Rubi

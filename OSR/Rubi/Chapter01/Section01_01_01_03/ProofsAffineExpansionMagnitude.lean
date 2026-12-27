module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedRules058To081AndUnreleasedRules070To072AndVersion4_16Rules001To004WithPowersOfLinear
public import OSR.Rubi.Chapter01.Section01_01_01_03.StatedVersion4_16Rules030To069WithPowersOfLinear
public import OSR.Toolkit.MagnitudePowerTransfer
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Two-integral expansions using magnitude rather than phase of the affine denominator -/

namespace OSR.Rubi
namespace AffineMagnitudeExpansion
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit MagnitudePowerTransfer

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

abbrev lin (a b : String) : Expr := add (v a) (mul (v b) (v "x"))
abbrev affineC : Expr := lin "c" "d"
abbrev affineA : Expr := lin "a" "b"
abbrev affineE : Expr := lin "e" "f"
abbrev magD : Expr := magnitude (v "d")
abbrev magF : Expr := magnitude (v "f")
abbrev neg (e : Expr) : Expr := mul (.int (-1)) e
abbrev p := v "p"
abbrev wt (m k : Expr) : Expr :=
  mul (mul (.pow affineA m) (.pow affineC (v "n"))) (.pow (magnitude affineC) k)
abbrev tripleProduct : Expr := mul (mul (.pow affineA (v "m")) (.pow affineC (v "n"))) (.pow affineE p)
abbrev guards : List Condition := [.ne (v "d") (.int 0), .ne (v "f") (.int 0)]

/-- Reciprocal powers on a positive magnitude, with both exponents allowed. -/
private theorem cancel_magnitude (L : InterpretationLaws I P) (S : Laws I P)
    {u k : 𝕜} (h : I.lt 0 u) : P.pow u (-k) = (P.pow u k)⁻¹ := by
  have he := S.addPow (m := k) (p := -k) h
  rw [add_neg_cancel] at he
  have hz : P.pow u 0 = 1 := by
    simpa using L.pow.pow_int u 0
  rw [hz] at he
  exact eq_inv_of_mul_eq_one_right he.symm

abbrev q : Expr :=
  add (add (mul (mul (v "d") (v "e")) p) (mul (neg (mul (v "c") (v "f"))) (add p (.int (-1)))))
    (mul (mul (v "d") (v "f")) (v "x"))
abbrev fcoef : Expr := .pow magF (add p (.int (-1)))
abbrev dcoef : Expr := .pow magD p
abbrev firstWeight : Expr := wt (v "m") (add p (.int (-1)))
abbrev firstRhs : Expr := add (mul (mul fcoef (inv dcoef)) (v "I1")) (mul fcoef (v "I2"))
abbrev firstIntegrals : List (String × Expr) :=
  [("I1", mul firstWeight q),
   ("I2", mul firstWeight (add (mul (.pow affineE p)
     (mul (.pow (magnitude affineC) (neg (add p (.int (-1))))) (inv fcoef))) (neg (mul q (inv dcoef)))))]

abbrev secondWeight : Expr := wt (add (v "m") (.int (-1))) (add p (.int 1))
abbrev secondCoef : Expr := mul (mul (v "b") (.pow magD (neg (add p (.int 1))))) (.pow magF p)
abbrev secondRhs : Expr := add (mul secondCoef (v "I1")) (v "I2")
abbrev secondIntegrals : List (String × Expr) :=
  [("I1", secondWeight),
   ("I2", mul secondWeight (add (mul (mul affineA (.pow affineE p))
     (.pow (magnitude affineC) (neg (add p (.int 1))))) (neg secondCoef)))]

theorem first_holds (L : InterpretationLaws I P) (S : Laws I P) :
    ReductionHoldsForAllExponents I P "x" guards tripleProduct firstRhs firstIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [guards, tripleProduct, firstRhs, firstIntegrals, firstWeight, wt, q, fcoef, dcoef,
    affineA, affineC, affineE, magD, magF, lin, neg, p, magnitude, add, mul, v, inv] at hc hF ⊢
  simp only [assignmentWithIntegrals, List.foldl, Prod.fst, Prod.snd] at ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, not_false_eq_true, and_true, neg_one_mul] at hF ⊢
  obtain ⟨hd, hf⟩ := hc
  obtain ⟨⟨ha, hc⟩, he⟩ := hF
  have hC := S.pos (L.pow.ne_zero _ _ hc)
  have hD := S.powPos (p := env "p") (S.pos hd)
  have hF := S.powPos (p := env "p" + -1) (S.pos hf)
  have hCp := S.powPos (p := env "p" + -1) hC
  have hCn := S.powPos (p := -(env "p" + -1)) hC
  refine ⟨?_, ?_, ?_⟩
  · simp only [ha, hc, he, hCp, hCn, hD, hF, S.absDefined, L.pow_ne hD, L.pow_ne hF, and_true, true_and, not_false_eq_true]
  · simp only [hD, hF, S.absDefined, L.pow_ne hD, and_true, true_and, not_false_eq_true]
  rw [cancel_magnitude L S hC]
  have hu := L.pow_ne hCp
  have hd' := L.pow_ne hD
  have hf' := L.pow_ne hF
  generalize P.pow (I.fn .abs (env "c" + env "d" * x)) (env "p" + -1) = u at hu ⊢
  generalize P.pow (I.fn .abs (env "d")) (env "p") = d at hd' ⊢
  generalize P.pow (I.fn .abs (env "f")) (env "p" + -1) = f at hf' ⊢
  generalize P.pow (env "a" + env "b" * x) (env "m") = pa
  generalize P.pow (env "c" + env "d" * x) (env "n") = pc
  generalize P.pow (env "e" + env "f" * x) (env "p") = pe
  field_simp
  ring

theorem second_holds (L : InterpretationLaws I P) (S : Laws I P) :
    ReductionHoldsForAllExponents I P "x" guards tripleProduct secondRhs secondIntegrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [guards, tripleProduct, secondRhs, secondIntegrals, secondWeight, wt, secondCoef,
    affineA, affineC, affineE, magD, magF, lin, neg, p, magnitude, add, mul, v, inv] at hc hF ⊢
  simp only [assignmentWithIntegrals, List.foldl, Prod.fst, Prod.snd] at ⊢
  read_rule at hc hF ⊢
  simp only [Bool.and_false, Bool.false_eq_true, false_and, false_or, not_false_eq_true, and_true, neg_one_mul] at hF ⊢
  obtain ⟨hd, hf⟩ := hc
  obtain ⟨⟨ha, hc⟩, he⟩ := hF
  have hC := S.pos (L.pow.ne_zero _ _ hc)
  have hD := S.powPos (p := -(env "p" + 1)) (S.pos hd)
  have hF := S.powPos (p := env "p") (S.pos hf)
  have hCp := S.powPos (p := env "p" + 1) hC
  have hCn := S.powPos (p := -(env "p" + 1)) hC
  have ha' := L.pow.defined_add_neg_one ha
  refine ⟨?_, ?_, ?_⟩
  · simp only [ha', hc, he, hCp, hCn, hD, hF, S.absDefined, and_true, true_and, not_false_eq_true]
  · simp only [hD, hF, S.absDefined, and_true, true_and, not_false_eq_true]
  rw [cancel_magnitude L S hC, L.pow.pow_add_neg_one _ (L.pow.ne_zero _ _ ha)]
  have hu := L.pow_ne hCp
  have ha0 := L.pow.ne_zero _ _ ha
  generalize P.pow (I.fn .abs (env "c" + env "d" * x)) (env "p" + 1) = u at hu ⊢
  generalize P.pow (env "a" + env "b" * x) (env "m") = pa
  generalize P.pow (env "c" + env "d" * x) (env "n") = pc
  generalize P.pow (env "e" + env "f" * x) (env "p") = pe
  generalize env "a" + env "b" * x = a at ha0 ⊢
  field_simp
  ring

end AffineMagnitudeExpansion

open AffineMagnitudeExpansion OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit MagnitudePowerTransfer

/-- Retain the two-integral split with positive magnitudes for the separate powers. -/
def rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients : CalculusRule :=
  { rubi01_01_01_03Rule062ThreeLinearPowersExpansion with
    id := "integration.rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:62"
    body := tripleProduct
    result := firstRhs
    integrals := firstIntegrals
    conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_real :
    rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .real :=
  first_holds .real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_complex :
    rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  first_holds .complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Rule062ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Retain the two-integral split with positive magnitudes for the separate powers. -/
def rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansion with
    id := "integration.rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:54"
    body := tripleProduct
    result := firstRhs
    integrals := firstIntegrals
    conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_real :
    rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .real :=
  first_holds .real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_complex :
    rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  first_holds .complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Version4_16Rule054ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Retain the two-integral split with positive magnitudes for the separate powers. -/
def rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients : CalculusRule :=
  { rubi01_01_01_03Rule063ThreeLinearPowersExpansion with
    id := "integration.rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p.m:63"
    body := tripleProduct
    result := secondRhs
    integrals := secondIntegrals
    conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_real :
    rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .real :=
  second_holds .real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_complex :
    rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  second_holds .complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Rule063ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

/-- Retain the two-integral split with positive magnitudes for the separate powers. -/
def rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients : CalculusRule :=
  { rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansion with
    id := "integration.rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients"
    legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.1 Linear/1.1.1.3 (a+b x)^m (c+d x)^n (e+f x)^p:55"
    body := tripleProduct
    result := secondRhs
    integrals := secondIntegrals
    conditions := [.ne (.var "d") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_real :
    rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .real :=
  second_holds .real MagnitudePowerTransfer.real

example :
    let env : String → ℝ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .real .real env rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .real .real env rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.real, PowerExtension.real, Complex.mem_slitPlane_iff]

theorem rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients_holds_complex :
    rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  second_holds .complex MagnitudePowerTransfer.complex

example :
    let env : String → ℂ := fun k => if k = "x" then 0 else if k = "p" then 1/2 else 1
    AllConditionsHold .complex .complex env rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.conditions ∧
    TermIsDefined .complex .complex env rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients.body := by
  norm_num [rubi01_01_01_03Version4_16Rule055ThreeLinearPowersExpansionWithMagnitudeCoefficients, guards, tripleProduct, affineA, affineC, affineE, p, lin,
    add, mul, v, AllConditionsHold, ConditionHolds, TermIsDefined, exprValue,
    FieldInterpretation.complex, PowerExtension.complex, Complex.mem_slitPlane_iff]

end OSR.Rubi

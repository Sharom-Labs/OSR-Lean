module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_02_04.StatedRules041To042
public import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.InverseSecantSubstitution
import OSR.Toolkit.ReductionScale
import OSR.Toolkit.WeightedArccosh

@[expose] public section
noncomputable section

/-! # Real arccosh substitution with the scale kept inside the monomial power -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

namespace RealArccoshScale

def mul := Expr.app2 .mul
def add := Expr.app2 .add
def sub := Expr.app2 .sub
def inv (u : Expr) := Expr.pow u (.int (-1))
def root (u : Expr) := Expr.app2 .root u (.int 2)
def x := Expr.var "x"
def c := Expr.var "c"
def u := mul c x
def s := Expr.app1 .arccosh u
def rQuad := root (add (.var "d") (mul (.var "e") (.pow x (.int 2))))
def rPair := mul (root (add (.var "d1") (mul (.var "e1") x)))
  (root (add (.var "d2") (mul (.var "e2") x)))
def chart (r : CalculusRule) (den : Expr) (conditions : List Condition) : CalculusRule :=
  { r with
    shape := .antiderivSubst
    result := mul (mul (inv c) (mul (mul (root (add (.int 1) u)) (root (add (.int (-1)) u))) (inv den))) (.var "I1")
    integrals := [("I1", mul (.pow (mul (.var "f") (Expr.app2 .div (.app1 .cosh x) c)) (.var "m")) (add (.var "a") (mul (.var "b") x)))]
    substs := [("I1", s)]
    offCutComplex := []
    description := "Use a real arccosh substitution without splitting the sign of the monomial base"
    conditions := conditions }

end RealArccoshScale

open RealArccoshScale

/-- Substitute the real arccosh, leaving the scaled monomial intact. -/
def rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution : CalculusRule :=
  { chart rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm rQuad
    [.eq (add (mul (.pow c (.int 2)) (.var "d")) (.var "e")) (.int 0)] with
    id := "integration.rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution" }

noncomputable def rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.conditions rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.body rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.result rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.integrals rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution, rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedForm, chart, rQuad, rPair, mul, add, inv, root, c, x, u, s] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d" + env "e" * v ^ 2) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hr : I.rootDefined (env "d" + env "e" * t ^ 2) 2 := by tauto
  have Y1 : I.root (env "d" + env "e" * t ^ 2) 2 ≠ 0 := by tauto
  have Y0 := ic.radicand_ne_zero_of_root_ne_zero hr Y1
  have sR := hasLogarithmicDerivativeAt_root_quadratic cc ic L c0 hNN he hr Y0
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  have hm : I.fn .cosh (I.fn .arccosh (env "c" * t)) / env "c" = t := by
    rw [a2]
    field_simp
  simp only [hm]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | tauto
  | (clear hd hu hN hNN ht
     generalize (env "a" + env "b" * I.fn .arccosh (env "c" * t)) = N at *
     generalize P.pow (env "f" * t) (env "m") = X at *
     generalize I.root (env "d" + env "e" * t ^ 2) 2 = s1 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.heads rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution.heads], fun E _ => rubi07_02_04Rule041XPowerTimesLinearInArccoshOverSqrtQuadraticBinomialClosedFormRealSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

/-- Substitute the real arccosh, leaving the scaled monomial intact. -/
def rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution : CalculusRule :=
  { chart rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm rPair
    [.eq (.var "e1") (mul c (.var "d1")), .eq (.var "e2") (mul (mul (.int (-1)) c) (.var "d2"))] with
    id := "integration.rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution" }

noncomputable def rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.heads : List HeadSemantics := []

theorem rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) (cc : ArccoshDerivativeLaws I) (V : ArccoshValueLaws I)
    (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.conditions rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.body rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.result rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.integrals rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution, rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedForm, chart, rQuad, rPair, mul, add, inv, root, c, x, u, s] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨h₁, h₂⟩ := hc
  refine ⟨fun v => I.fn .arccosh (env "c" * v), fun v => ((I.root (-1 + (env "c" * v)) 2)⁻¹ * (I.root (1 + (env "c" * v)) 2)⁻¹ * (env "c")),
    fun v => (env "c")⁻¹ * ((I.root (1 + env "c" * v) 2 * I.root (-1 + env "c" * v) 2) * (I.root (env "d1" + env "e1" * v) 2 * I.root (env "d2" + env "e2" * v) 2)⁻¹), fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.fnDefined .arccosh (env "c" * t) := by tauto
  have hNN : ∀ᶠ v in 𝓝 t, I.fnDefined .arccosh (env "c" * v) := hN.mono fun v hv => by tauto
  have c0 : env "c" ≠ 0 := fun h => cc.zero (by simpa [h] using hf)
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have B0 := cc.ne _ _ _ hNN hu c0
  obtain ⟨g1, g2, A0⟩ := cc.root _ hf
  have rA := L.root_ne_zero g2 A0
  have rB := L.root_ne_zero g1 B0
  have sA := L.root_sq _ g2
  have sB := L.root_sq _ g1
  have hd := (cc.arccosh _ hf B0).comp t hu
  have a1 := V.sinh_arccosh _ hf
  have a2 := V.cosh_arccosh _ hf
  have hr : I.rootDefined (env "d1" + env "e1" * t) 2 := by tauto
  have hr2 : I.rootDefined (env "d2" + env "e2" * t) 2 := by tauto
  have Y1 : I.root (env "d1" + env "e1" * t) 2 * I.root (env "d2" + env "e2" * t) 2 ≠ 0 := by tauto
  have Z1 := left_ne_zero_of_mul Y1
  have Z2 := right_ne_zero_of_mul Y1
  have sR := hasLogarithmicDerivativeAt_root_linear_mul_root_linear cc ic L c0 hNN h₁ h₂ hr hr2 (ic.radicand_ne_zero_of_root_ne_zero hr Z1) (ic.radicand_ne_zero_of_root_ne_zero hr2 Z2)
  have sS := cc.hasLogarithmicDerivativeAt_arccosh_roots ic L c0 hNN
  have hm : I.fn .cosh (I.fn .arccosh (env "c" * t)) / env "c" = t := by
    rw [a2]
    field_simp
  simp only [hm]
  refine ⟨hd, mul_ne_zero (mul_ne_zero (inv_ne_zero rB) (inv_ne_zero rA)) c0, (((sS.mul sR.inv).hasDerivAt_zero (by ring)).const_mul _).congr_deriv (mul_zero _), ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | exact L.fn.cosh_def _
  | tauto
  | (clear hd hu hN hNN ht
     generalize (env "a" + env "b" * I.fn .arccosh (env "c" * t)) = N at *
     generalize P.pow (env "f" * t) (env "m") = X at *
     generalize I.root (env "d1" + env "e1" * t) 2 = s1 at *
     generalize I.root (env "d2" + env "e2" * t) 2 = s2 at *
     generalize I.root (1 + env "c" * t) 2 = A at *
     generalize I.root (-1 + env "c" * t) 2 = B at *
     field_simp)

theorem rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.heads rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution.heads], fun E _ => rubi07_02_04Rule042XPowerTimesLinearInArccoshOverTwoSqrtsOfLinearClosedFormRealSubstitution_holds_of_laws (.realWithHeads E) (InverseFunctionDerivativeLaws.real_with_heads E) (ArccoshDerivativeLaws.real_with_heads E)
    ⟨ArccoshValueLaws.real.cosh_arccosh, ArccoshValueLaws.real.sinh_arccosh⟩ nonzeroDerivativeMapsAreOpen_real⟩

end OSR.Rubi

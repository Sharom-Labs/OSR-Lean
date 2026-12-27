module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_01_06.StatedRules001To059
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import Aesop.Frontend.Tactic
import Aesop.Main
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Rotate shifted sine–cosine radicals into a single cosine -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealRadicalPhase

def add := Expr.app2 .add
def sub := Expr.app2 .sub
def mul := Expr.app2 .mul
def div := Expr.app2 .div
def sq (v : Expr) := Expr.pow v (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def c := Expr.var "c"
def e := Expr.var "e"
def z := add (.var "d") (mul e (.var "x"))
def r (v : Expr) := Expr.app2 .root v (.int 2)
def u := add (add a (mul b (.app1 .cos z))) (mul c (.app1 .sin z))
def φ := Expr.app1 .arctan (div c b)
def amplitude := mul b (r (add (.int 1) (sq (div c b))))
def weight (inv : Bool) (v : Expr) := if inv then div (.int 1) (r v) else r v

def chart (r0 : CalculusRule) (inv : Bool) : CalculusRule :=
  { r0 with
    x := "x"
    body := weight inv u
    result := mul (div (.int 1) e) (.var "I1")
    integrals := [("I1", weight inv (add a (mul amplitude (.app1 .cos (.var "x")))))]
    substs := [("I1", sub z φ)]
    description := "Real signed phase rotation into a single cosine radical"
    conditions := [.ne b (.int 0), .ne e (.int 0)] }

private theorem phase_value {a b c z : ℝ} (hb : b ≠ 0) :
    a + b * √(1 + (c / b) ^ 2) * Real.cos (z - Real.arctan (c / b)) =
      a + b * Real.cos z + c * Real.sin z := by
  rw [Real.cos_sub, Real.cos_arctan, Real.sin_arctan]
  have h : 0 < √(1 + (c / b) ^ 2) := by positivity
  field_simp [hb, h.ne']
  ring

open Lean.Parser.Tactic in
macro "read_radical_phase" loc:(location)? : tactic =>
  `(tactic| simp [chart, weight, amplitude, φ, u, r, z, RealRadicalPhase.add, RealRadicalPhase.sub,
    RealRadicalPhase.mul, RealRadicalPhase.div, RealRadicalPhase.sq, RealRadicalPhase.a, RealRadicalPhase.b,
    RealRadicalPhase.c, RealRadicalPhase.e, ConditionHoldsWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, DefinedWithPowers,
    evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    intValue?_eq_some_iff, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two, intValue_real_two] $[$loc]?)

private theorem holds (E : HeadInterpretation ℝ) (r0 : CalculusRule) (inv : Bool) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart r0 inv).conditions (chart r0 inv).body
      (chart r0 inv).result (chart r0 inv).integrals (chart r0 inv).substs := by
  refine substitutionHoldsForAllExponents_of_local ?_
  cases inv <;> (intro env hc x hF; read_radical_phase at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e at *
    obtain ⟨hb, he⟩ := hc
    have eq (v : ℝ) := phase_value (a := a) (c := c) (z := d + e * v) hb
    have deriv := (((hasStrictDerivAt_id x).const_mul e).const_add d).sub_const (Real.arctan (c/b))
    simp only [mul_one] at deriv
    have hRadicand : 0 ≤ 1 + (c / b) ^ 2 := by positivity
    refine ⟨hb, 1 / e, e, deriv, he, ?_, ?_, ?_⟩
    · simp only [eq]
      aesop
    · rw [eq]
      field_simp [he]
    · intro Φ v
      simp [he, one_div]

end RealRadicalPhase

/-- Rotate the real sine–cosine combination without taking the square root of a signed coefficient. -/
def rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase : CalculusRule :=
  { RealRadicalPhase.chart rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution false with
    id := "integration.rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase" }

def rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase.heads : List HeadSemantics := []

theorem rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase_holds_real :
    rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase.HoldsForAllExponentsWithHeads rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase.heads .real :=
  ⟨by simp [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalPhase.holds E rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitution false⟩

/-- At `d=x=0` and `a=b=c=e=1`, the radicand is positive with derivative `1`. -/
private theorem radical_phase_instance_6 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase
    let env : String → ℝ := fun v => if v = "d" ∨ v = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_06Rule006SqrtOfLinearInCosAndSinSubstitutionRealPhase]
  read_radical_phase

/-- Rotate the real sine–cosine combination without taking the square root of a signed coefficient. -/
def rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase : CalculusRule :=
  { RealRadicalPhase.chart rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution true with
    id := "integration.rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase" }

def rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase.heads : List HeadSemantics := []

theorem rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase_holds_real :
    rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase.HoldsForAllExponentsWithHeads rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase.heads .real :=
  ⟨by simp [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase.heads, AllHeadsHaveMeaning],
    fun E _ => RealRadicalPhase.holds E rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitution true⟩

/-- At `d=x=0` and `a=b=c=e=1`, the radicand is positive with derivative `1`. -/
private theorem radical_phase_instance_16 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase
    let env : String → ℝ := fun v => if v = "d" ∨ v = "x" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧ DefinedWithPowers I P env r.body := by
  simp only [rubi04_01_06Rule016OneOverSqrtOfLinearInCosAndSinSubstitutionRealPhase]
  read_radical_phase

end OSR.Rubi

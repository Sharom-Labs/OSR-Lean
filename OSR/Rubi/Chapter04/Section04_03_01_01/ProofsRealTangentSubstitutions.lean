module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_01_01.StatedRules001To015
public import OSR.Toolkit.IntegerLiterals
public import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealTrigRule
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # Real affine-tangent substitutions with their full quadratic Jacobian -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace RealTangentSubstitution

def add := Expr.app2 .add
def mul := Expr.app2 .mul
def sq (u : Expr) := Expr.pow u (.int 2)
def a := Expr.var "a"
def b := Expr.var "b"
def d := Expr.var "d"
def x := Expr.var "x"
def y := mul b (.app1 .tan (add (.var "c") (mul d x)))
def weight (root : Bool) (z : Expr) : Expr := if root then .app2 .root (add a z) (.int 2)
  else .pow (add a z) (.var "n")
def chart (r : CalculusRule) (root : Bool) : CalculusRule :=
  { r with
    body := weight root y
    result := mul (Expr.app2 .div b d) (.var "I1")
    integrals := [("I1", Expr.app2 .div (weight root x) (add (sq b) (sq x)))]
    substs := [("I1", y)]
    description := "Real tangent substitution retaining the positive quadratic Jacobian"
    conditions := [.ne b (.int 0), .ne d (.int 0)] }

open Lean.Parser.Tactic in
macro "read_tangent_subst" loc:(location)? : tactic =>
  `(tactic| simp [chart, y, weight, RealTangentSubstitution.add, RealTangentSubstitution.mul,
    RealTangentSubstitution.sq, RealTangentSubstitution.a, RealTangentSubstitution.b,
    RealTangentSubstitution.d, RealTangentSubstitution.x, ConditionHoldsWithPowers,
    assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
    DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
    FieldInterpretation.withHeadInterpretation, pow_defined_iff_real, realWithHeads_pow, Real.rpow_two,
    intValue_real_two, intValue?_eq_some_iff] $[$loc]?)

private theorem subst_holds (E : HeadInterpretation ℝ) (r : CalculusRule) (root : Bool) :
    SubstitutionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) "x" (chart r root).conditions (chart r root).body
      (chart r root).result (chart r root).integrals (chart r root).substs := by
  refine substitutionHoldsForAllExponents_of_local ?_
  cases root <;> (intro env hc t hF; read_tangent_subst at hc hF ⊢)
  all_goals
    generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d at *
    obtain ⟨hb, hd⟩ := hc
    have hC := hF.1
    have hCs := hC.self_of_nhds
    have hQ (w : ℝ) : 0 < b ^ 2 + w ^ 2 := by positivity
    have hD := (RealRule.hasStrictDerivAt_tan_line hCs).const_mul b
    simp only [← div_eq_mul_inv, ← Real.tan_eq_sin_div_cos] at hD
    refine ⟨hC, b / d, _, hD, by positivity, ?_, ?_, ?_⟩
    · exact ⟨hF.2, .of_forall fun _ => (hQ _).ne'⟩
    · have hJ := RealRule.one_add_sin_div_cos_sq hCs (Real.sin_sq_add_cos_sq (c + d * t))
      simp only [← div_eq_mul_inv, ← Real.tan_eq_sin_div_cos, sq_abs] at hJ
      rw [← hJ]
      field_simp [hb, hd, (hQ _).ne']
    · intro Φ v
      simp [hd, div_eq_mul_inv]

end RealTangentSubstitution

/-- With `a=b=d=1` and `c=x=0` the transformed integrand is defined and nonconstant (take `n=2` for a power). -/
def rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic : CalculusRule :=
  { RealTangentSubstitution.chart rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution true with
    id := "integration.rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic" }

def rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic_holds_real :
    rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTangentSubstitution.subst_holds E rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitution true⟩

private theorem tangent_subst_instance_010 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic
    let s : String → ℝ := fun v => if v = "c" ∨ v = "x" then 0 else if v = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_01Rule010SqrtOfLinearInTanSubstitutionRealQuadratic]
  read_tangent_subst

/-- With `a=b=d=1` and `c=x=0` the transformed integrand is defined and nonconstant (take `n=2` for a power). -/
def rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic : CalculusRule :=
  { RealTangentSubstitution.chart rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution false with
    id := "integration.rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic" }

def rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic.heads : List HeadSemantics := []

theorem rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic_holds_real :
    rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic.HoldsForAllExponentsWithHeads rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic.heads .real :=
  ⟨by simp [rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic.heads, AllHeadsHaveMeaning],
    fun E _ => RealTangentSubstitution.subst_holds E rubi04_03_01_01Rule011PowerOfLinearInTanSubstitution false⟩

private theorem tangent_subst_instance_011 :
    let E := HeadInterpretation.none (α := ℝ)
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic
    let s : String → ℝ := fun v => if v = "c" ∨ v = "x" then 0 else if v = "n" then 2 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P s c) ∧ DefinedWithPowers I P s r.body := by
  simp only [rubi04_03_01_01Rule011PowerOfLinearInTanSubstitutionRealQuadratic]
  read_tangent_subst
  norm_num [RealPowerIsDefined]

end OSR.Rubi

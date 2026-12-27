module

public import OSR.Toolkit.Sine
import OSR.Core.FractionalEntry
import OSR.SymbolicDerivative.IntegralValues

@[expose] public section
noncomputable section

/-! # Section 4.1: poles, and tangent and cotangent in terms of sine and cosine -/

namespace OSR.Rubi.Section04_01

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
open Lean.Parser.Tactic
local syntax "rnorm" simpArgs (location)? : tactic
macro_rules
  | `(tactic| rnorm [$xs,*] $[$loc:location]?) => `(tactic| norm_num [$xs,*] $[$loc:location]?)

theorem not_holds_of_undefined_substitution {r : CalculusRule} (shape : r.shape = .antiderivSubst) {env : String → ℝ} {t : ℝ}
    (guards : ∀ k ∈ r.conditions, k.Holds FieldInterpretation.real env)
    (input : ∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env r.x v) r.body)
    {i : String × Expr} (mem : i ∈ r.integrals) {g : Expr} (lookup : r.substs.lookup i.1 = some g)
    (bad : ¬Defined FieldInterpretation.real (Function.update env r.x t) g) : ¬r.Holds .real := by
  intro holds
  have h : SubstitutionHolds FieldInterpretation.real r.x r.conditions r.body r.result r.integrals r.substs := by
    simpa [CalculusRule.Holds, shape] using holds
  exact bad ((((h env guards t input).1 i mem).1.self_of_nhds _ lookup))

noncomputable def sampleForSubstitutionPole (rad : Bool) (s : String) : ℝ :=
  if rad then match s with
    | "a" | "c" | "f" => 1 | "b" => -1 | "e" => Real.pi/2 | _ => 0
  else if s="d" then 1 else 0

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

def leftFactorsOfThreeSummands : Expr → Expr × Expr × Expr
  | .app2 .add (.app2 .add (.app2 .mul A _) (.app2 .mul _ (.app2 .mul B _))) (.app2 .mul _ (.app2 .mul C _)) => (A,B,C)
  | _ => (.int 0,.int 0,.int 0)

theorem three_integral_expansion_holds_real {cs : List Condition} (F X Y Z A B C : Expr)
    (hA : "x" ∉ A.varList ∧ ∀ h ∈ Toolkit.threeShortIntegralNames, h ∉ A.varList)
    (hB : "x" ∉ B.varList ∧ ∀ h ∈ Toolkit.threeShortIntegralNames, h ∉ B.varList)
    (hC : "x" ∉ C.varList ∧ ∀ h ∈ Toolkit.threeShortIntegralNames, h ∉ C.varList)
    (work : ∀ env : String → ℝ, (∀ g ∈ cs, g.Holds .real env) → ∀ t,
      let e := Function.update env "x" t
      Defined .real e F →
        Defined .real env A ∧ Defined .real env B ∧ Defined .real env C ∧
        Defined .real e X ∧ Defined .real e Y ∧ Defined .real e Z ∧
        eval .real e F = eval .real env A * eval .real e X -
          eval .real env B * eval .real e Y - eval .real env C * eval .real e Z) :
    ReductionHolds FieldInterpretation.real "x" cs F (Toolkit.threeIntegralCombination A B C) [("I1",X),("I2",Y),("I3",Z)] := by
  intro env gs t source
  obtain ⟨a,b,c,_,_,_,eq⟩ := work env gs t source.self_of_nhds
  refine ⟨?_,fun Φ hΦ => ?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl | rfl
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.1
    · exact source.mono fun z hz => (work env gs z hz).2.2.2.2.2.1
  · have x := hΦ ("I1",X) (by simp)
    have y := hΦ ("I2",Y) (by simp)
    have z := hΦ ("I3",Z) (by simp)
    refine ⟨Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons,List.map_nil,Defined,
        (eval_assignmentWithIntegralValues_const hA.1 hA.2 env Φ v).2,(eval_assignmentWithIntegralValues_const hB.1 hB.2 env Φ v).2,
        (eval_assignmentWithIntegralValues_const hC.1 hC.2 env Φ v).2,a,b,c,true_and]
    · rw [eq]
      convert ((x.const_mul (eval .real env A)).sub (y.const_mul (eval .real env B))).sub
        (z.const_mul (eval .real env C)) using 1
      funext v
      simp only [List.map_cons,List.map_nil,eval,
        (eval_assignmentWithIntegralValues_const hA.1 hA.2 env Φ v).1,(eval_assignmentWithIntegralValues_const hB.1 hB.2 env Φ v).1,
        (eval_assignmentWithIntegralValues_const hC.1 hC.2 env Φ v).1]
      simp [assignmentWithIntegralValues, sub_eq_add_neg]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_sin_eq (u : ℝ) : FieldInterpretation.real.sin u = Real.sin u := rfl

theorem real_cos_eq (u : ℝ) : FieldInterpretation.real.cos u = Real.cos u := rfl

theorem real_tan_eq (u : ℝ) : FieldInterpretation.real.tan u = Real.tan u := rfl

theorem real_tanDefined_iff (u : ℝ) : FieldInterpretation.real.tanDefined u ↔ Real.cos u ≠ 0 := Iff.rfl

theorem one_sub_sin_sq (u : ℝ) : 1 + -Real.sin u ^ 2 = Real.cos u ^ 2 := by
  rw [Real.sin_sq]; ring

end

end OSR.Rubi.Section04_01

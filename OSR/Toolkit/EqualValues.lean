module

public import OSR.Calculus
public import OSR.Toolkit.ExpressionAbbreviations
import OSR.FractionalPower.Semantics

@[expose] public section
noncomputable section

/-! # Expressions with equal values wherever they are defined. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

def EqualValuesWhereDefined (l r:Expr) : Prop := Defined I E l → Defined I E r ∧ eval I E l = eval I E r

theorem equalValuesWhereDefined_powerExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (powerExpression l v) (powerExpression r v) := by
  rintro ⟨hl,hd,k,hk,nz⟩
  obtain ⟨hr,eq⟩ := h hl
  refine ⟨⟨hr,hd,k,hk,eq ▸ nz⟩,?_⟩
  simp [eval,hk,eq]

theorem equalValuesWhereDefined_productExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (productExpression v l) (productExpression v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v * ·) eq⟩

theorem equalValuesWhereDefined_sumExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (sumExpression v l) (sumExpression v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v + ·) eq⟩

theorem rewriting_holds_of_equal_values {F H:Expr} {cs:List Condition}
    (point: ∀ (env:String→K), (∀ g ∈ cs, g.Holds I env) → ∀ w, EqualValuesWhereDefined I (Function.update env "x" w) F H) :
    ReductionHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,assignmentWithIntegralValues] using slopes ("I1",H) (by simp)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

abbrev reciprocalOfCTimesXPowerN := powerExpression (productExpression (.var "c") (powerExpression (.var "x") (.var "n"))) (.int (-1))

abbrev xPowerNegativeNOverC := productExpression (powerExpression (.var "x") (productExpression (.int (-1)) (.var "n"))) (powerExpression (.var "c") (.int (-1)))

theorem equalValuesWhereDefined_reciprocalOfCTimesXPowerN : EqualValuesWhereDefined I E reciprocalOfCTimesXPowerN xPowerNegativeNOverC := by
  intro source
  have hm : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hv : I.toInt? (E "n") with _ | k
  · simp [Defined,eval,hv] at source
  have neg : I.toInt? (-(E "n"))=some (-k) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hv]; push_cast; rfl)
  simp [Defined,eval,hv,hm] at source
  have nz : 0 < k → E "x"≠0 := by
    intro pos eq; have h := source.2.2
    rw [eq,zero_zpow k pos.ne'] at h
    exact h rfl
  simp [Defined,eval,hv,hm,neg,source.2.1]
  exact nz

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)

theorem equalValuesWhereDefined_unary_operation {L R : Expr} (op : UnaryOperation) (h : EqualValuesWhereDefined I E L R) :
    EqualValuesWhereDefined I E (.app1 op L) (.app1 op R) := by
  intro src
  cases op <;> simp only [Defined,eval] at src ⊢ <;> first
    | (obtain ⟨hd,he⟩ := h src; exact ⟨hd,congrArg _ he⟩)
    | (obtain ⟨hd,he⟩ := h src.1; exact ⟨⟨hd, he ▸ src.2⟩,congrArg _ he⟩)

end

end OSR.Toolkit

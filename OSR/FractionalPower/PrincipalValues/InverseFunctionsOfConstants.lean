module

public import OSR.FractionalPower.PrincipalValues.Transfer

@[expose] public section

/-!
# Inverse functions of constants

`UnaryOperation.cutTerms o a` lists terms that have to stay off the cut `(-∞, 0]` so that `o a` is off its own cuts, such as
`1 - a²` for `arcsin a`.

`PrincipalDomain.complexRoots` gives only roots and powers of constants their principal values, and leaves the inverse
functions of constants undefined on their cuts.  A statement with it is one with `PrincipalDomain.complex` if the integrand
and the conditions have no inverse function of a constant (`CalculusRule.hasNoConstantArguments`).

Two facts about Mathlib's `Complex.arctan` at the end say where its value is a placeholder, and that it is not odd on its cuts.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

/-- The terms that have to be off the cut `(-∞, 0]` so that the function is off its cuts. -/
def _root_.OSR.UnaryOperation.cutTerms (o : UnaryOperation) (a : Expr) : List Expr :=
  match o with
  | .arctan => [.app2 .add (.int 1) (.pow a (.int 2))]
  | .arctanh => [.app2 .add (.int 1) a, .app2 .sub (.int 1) a]
  | .arcsin | .arccos => [.app2 .sub (.int 1) (.pow a (.int 2))]
  | .arcsinh => [.app2 .add (.pow a (.int 2)) (.int 1)]
  | .arccosh => [.app2 .sub a (.int 1)]
  | _ => []

/-- The argument of the function is off its cuts, for the functions that have no value there. -/
def IsOffFunctionCut {α : Type} [Field α] (I : FieldInterpretation α) (o : UnaryOperation) (z : α) : Prop :=
  match o with
  | .arctan => I.arctanDefined z
  | o => o.isUndefinedOnCut = true → I.fnDefined o z

section CutTerms

variable {E : HeadInterpretation ℂ} {ρ : String → ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

theorem isOffFunctionCut_iff_cutTerms {o : UnaryOperation} {a : Expr} : IsOffFunctionCut J o (evalWithPowers J Q ρ a) ↔
    ∀ q ∈ o.cutTerms a, evalWithPowers J Q ρ q ∈ Complex.slitPlane := by
  have two : (PowerExtension.complexWithHeads E).pow (evalWithPowers J Q ρ a) ((2 : ℤ) : ℂ) = evalWithPowers J Q ρ a ^ 2 :=
    (Complex.cpow_intCast _ 2).trans (zpow_natCast _ 2)
  cases o <;> simp only [UnaryOperation.cutTerms, IsOffFunctionCut, UnaryOperation.isUndefinedOnCut, List.mem_cons, List.not_mem_nil,
    or_false, forall_eq_or_imp, forall_eq, evalWithPowers, two, Int.cast_one, true_implies, Bool.false_eq_true, false_implies,
    implies_true] <;> exact Iff.rfl

theorem variesWith_of_mem_cutTerms {o : UnaryOperation} {a q : Expr} {varying : List String} (hq : q ∈ o.cutTerms a) :
    q.variesWith varying = a.variesWith varying := by
  cases o <;> simp only [UnaryOperation.cutTerms, List.mem_cons, List.not_mem_nil, or_false] at hq <;>
    first
      | (rcases hq with rfl | rfl <;> simp [Expr.variesWith, Expr.varList])
      | (subst hq; simp [Expr.variesWith, Expr.varList])

end CutTerms

/-! ## Principal values for roots and powers only -/

/-- The principal value of a root or power of a constant, but no value of an inverse function on its cuts. -/
def PrincipalDomain.complexRoots : PrincipalDomain ℂ where
  root := PrincipalDomain.complex.root
  pow := PrincipalDomain.complex.pow
  fn
    | .arctan, z => FieldInterpretation.complex.arctanDefined z
    | o, z => FieldInterpretation.complex.fnDefined o z

theorem PrincipalValueLaws.complexRootsWithHeads (E : HeadInterpretation ℂ) :
    PrincipalValueLaws (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) .complexRoots where
  root := complex.root
  pow := complex.pow
  pow_int := complex.pow_int
  root_of_pos := complex.root_of_pos
  pow_of_pos := complex.pow_of_pos
  arctan _ h := h
  fn o _ h := by cases o <;> first | exact h | exact h.elim
  fn_of_not_isUndefinedOnCut o _ ho h := by cases o <;> first | exact h | cases ho

/-- Every argument of an inverse function other than `ln` varies. -/
def _root_.OSR.Expr.hasNoConstantArguments (varying : List String) : Expr → Bool
  | .var _ | .int _ | .const _ | .nil => true
  | .app1 o a => a.hasNoConstantArguments varying && (!o.isUndefinedOnCut || a.variesWith varying)
  | .head _ a | .fn _ a | .bind _ _ _ a => a.hasNoConstantArguments varying
  | .app2 _ a b | .pow a b | .cons a b => a.hasNoConstantArguments varying && b.hasNoConstantArguments varying

/-- `Expr.hasNoConstantArguments` for the terms of a condition. -/
def _root_.OSR.Condition.hasNoConstantArguments : Condition → Bool
  | .ne a b | .gt a b | .eq a b | .ge a b => a.hasNoConstantArguments [] && b.hasNoConstantArguments []
  | .int a | .nint a | .rat a | .nrat a | .defined a => a.hasNoConstantArguments []
  | .pred _ x b a => b.hasNoConstantArguments [x] && a.hasNoConstantArguments []
  | .or c d => c.hasNoConstantArguments && d.hasNoConstantArguments

/-- The integrand, what the rule leaves out, and the conditions have no inverse function of a constant other than `ln`. -/
def _root_.OSR.Calculus.CalculusRule.hasNoConstantArguments (r : CalculusRule) : Bool :=
  r.conditions.all Condition.hasNoConstantArguments && r.body.hasNoConstantArguments r.varyingVariables &&
    r.offCutComplex.all (Expr.hasNoConstantArguments r.varyingVariables) &&
    r.excluded.all (Expr.hasNoConstantArguments r.varyingVariables)

section

variable {E : HeadInterpretation ℂ}

local notation "J" => FieldInterpretation.complex.withHeadInterpretation E
local notation "Q" => PowerExtension.complexWithHeads E

/-- With values for roots only, an expression has a value on a smaller domain, and on the same one without inverse functions
of constants. -/
theorem hasValueOffCuts_complexRoots_and (varying : List String) (ρ : String → ℂ) (e : Expr) :
    ((HasValueOffCuts J Q .complexRoots varying ρ e → HasValueOffCuts J Q .complex varying ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complexRoots varying ρ e → ArgumentsHaveValuesOffCuts J Q .complex varying ρ e)) ∧
    (e.hasNoConstantArguments varying = true →
      (HasValueOffCuts J Q .complex varying ρ e → HasValueOffCuts J Q .complexRoots varying ρ e) ∧
      (ArgumentsHaveValuesOffCuts J Q .complex varying ρ e → ArgumentsHaveValuesOffCuts J Q .complexRoots varying ρ e)) := by
  have L := PrincipalValueLaws.complexWithHeads E
  have L' := PrincipalValueLaws.complexRootsWithHeads E
  induction e with
  | var | int | const | nil => simp [HasValueOffCuts, ArgumentsHaveValuesOffCuts]
  | app1 o a ih =>
    refine ⟨⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩, fun hb => ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩⟩
    · cases hv : a.variesWith varying <;> cases o <;> simp only [HasValueOffCuts, hv] <;> first
        | exact ih.1.1
        | exact And.imp_left ih.1.1
        | exact And.imp ih.1.1 (L.arctan _)
        | exact And.imp ih.1.1 (L.fn _ _)
    · simp only [Expr.hasNoConstantArguments, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hb
      have ih := (ih.2 hb.1).1
      cases hv : a.variesWith varying
      · have ho := hb.2.resolve_right (by simp [hv])
        cases o <;> simp only [HasValueOffCuts, hv] <;> first
          | exact ih
          | exact And.imp_left ih
          | exact And.imp ih fun h => L'.fn _ _ (L.fn_of_not_isUndefinedOnCut _ _ ho h)
          | cases ho
      · cases o <;> simp only [HasValueOffCuts, hv] <;> first | exact ih | exact And.imp_left ih
  | app2 o a b iha ihb =>
    refine ⟨⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩, fun hb => ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩⟩
    · cases o <;> simp only [HasValueOffCuts] <;> first
        | exact And.imp iha.1.1 ihb.1.1
        | exact And.imp iha.1.1 (And.imp_left ihb.1.1)
    · simp only [Expr.hasNoConstantArguments, Bool.and_eq_true] at hb
      cases o <;> simp only [HasValueOffCuts] <;> first
        | exact And.imp (iha.2 hb.1).1 (ihb.2 hb.2).1
        | exact And.imp (iha.2 hb.1).1 (And.imp_left (ihb.2 hb.2).1)
  | pow a b iha ihb =>
    refine ⟨⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩, fun hb => ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩⟩
    · simp only [HasValueOffCuts]; exact And.imp iha.1.1 (And.imp_left ihb.1.1)
    · simp only [Expr.hasNoConstantArguments, Bool.and_eq_true] at hb
      simp only [HasValueOffCuts]; exact And.imp (iha.2 hb.1).1 (And.imp_left (ihb.2 hb.2).1)
  | cons a b iha ihb =>
    refine ⟨⟨by simp [HasValueOffCuts], ?_⟩, fun hb => ⟨by simp [HasValueOffCuts], ?_⟩⟩
    · simp only [ArgumentsHaveValuesOffCuts]; exact And.imp iha.1.1 ihb.1.2
    · simp only [Expr.hasNoConstantArguments, Bool.and_eq_true] at hb
      simp only [ArgumentsHaveValuesOffCuts]; exact And.imp (iha.2 hb.1).1 (ihb.2 hb.2).2
  | head s a ih | fn s a ih =>
    refine ⟨⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩, fun hb => ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩⟩
    · simp only [HasValueOffCuts]; exact And.imp_left ih.1.2
    · simp only [HasValueOffCuts]; exact And.imp_left (ih.2 hb).2
  | bind s x b a _ ih =>
    refine ⟨⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩, fun hb => ⟨?_, by simp [ArgumentsHaveValuesOffCuts]⟩⟩
    · simp only [HasValueOffCuts]; exact And.imp_left ih.1.2
    · simp only [HasValueOffCuts]; exact And.imp_left (ih.2 hb).2

theorem hasValueOffCuts_of_complexRoots {varying : List String} {ρ : String → ℂ} {e : Expr}
    (h : HasValueOffCuts J Q .complexRoots varying ρ e) : HasValueOffCuts J Q .complex varying ρ e :=
  (hasValueOffCuts_complexRoots_and varying ρ e).1.1 h

theorem hasValueOffCuts_complexRoots_iff {varying : List String} {ρ : String → ℂ} {e : Expr}
    (hb : e.hasNoConstantArguments varying = true) :
    HasValueOffCuts J Q .complexRoots varying ρ e ↔ HasValueOffCuts J Q .complex varying ρ e :=
  ⟨hasValueOffCuts_of_complexRoots, ((hasValueOffCuts_complexRoots_and varying ρ e).2 hb).1⟩

theorem evalBodiesOffCuts_complexRoots (env : String → ℂ) {x : String} : ∀ {b : Expr}, b.hasNoConstantArguments [x] = true →
    evalBodiesOffCuts J Q .complexRoots env x b = evalBodiesOffCuts J Q .complex env x b ∧
      (HaveValuesSomewhereOffCuts J Q .complexRoots env x b ↔ HaveValuesSomewhereOffCuts J Q .complex env x b)
  | .cons b bs, hb => by
    simp only [Expr.hasNoConstantArguments, Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := evalBodiesOffCuts_complexRoots env (x := x) (b := bs) hb.2
    simp only [evalBodiesOffCuts, HaveValuesSomewhereOffCuts, h1, h2, hasValueOffCuts_complexRoots_iff hb.1, and_self]
  | .var _, _ | .int _, _ | .const _, _ | .app1 _ _, _ | .app2 _ _ _, _ | .pow _ _, _ | .nil, _ | .head _ _, _ | .fn _ _, _
  | .bind _ _ _ _, _ => ⟨rfl, Iff.rfl⟩

theorem conditionHoldsWithPrincipalValues_complexRoots_iff {env : String → ℂ} : ∀ {c : Condition}, c.hasNoConstantArguments = true →
    (ConditionHoldsWithPrincipalValues J Q .complexRoots env c ↔ ConditionHoldsWithPrincipalValues J Q .complex env c)
  | .or _ _, hb => by
    simp only [Condition.hasNoConstantArguments, Bool.and_eq_true] at hb
    exact or_congr (conditionHoldsWithPrincipalValues_complexRoots_iff hb.1) (conditionHoldsWithPrincipalValues_complexRoots_iff hb.2)
  | .ne _ _, hb | .gt _ _, hb | .eq _ _, hb | .ge _ _, hb => by
    simp only [Condition.hasNoConstantArguments, Bool.and_eq_true] at hb
    exact and_congr (hasValueOffCuts_complexRoots_iff hb.1) (and_congr_left' (hasValueOffCuts_complexRoots_iff hb.2))
  | .int _, hb | .nint _, hb | .rat _, hb | .nrat _, hb => and_congr_left' (hasValueOffCuts_complexRoots_iff hb)
  | .defined _, hb => hasValueOffCuts_complexRoots_iff hb
  | .pred _ x b a, hb => by
    simp only [Condition.hasNoConstantArguments, Bool.and_eq_true] at hb
    obtain ⟨h1, h2⟩ := evalBodiesOffCuts_complexRoots (E := E) env hb.1
    simp only [ConditionHoldsWithPrincipalValues, h1, h2]
    exact and_congr_left' ⟨(hasValueOffCuts_complexRoots_and [] env a).1.2, ((hasValueOffCuts_complexRoots_and [] env a).2 hb.2).2⟩

/-- What `CalculusRule.hasNoConstantArguments` says about the conditions, and the integrand off the cuts and away from the zeros. -/
theorem _root_.OSR.Calculus.CalculusRule.hasNoConstantArguments_iff {r : CalculusRule} : r.hasNoConstantArguments = true ↔
    ((∀ c ∈ r.conditions, c.hasNoConstantArguments = true) ∧ r.body.hasNoConstantArguments r.varyingVariables = true) ∧
      r.offCutComplex.all (Expr.hasNoConstantArguments r.varyingVariables) = true ∧
      r.excluded.all (Expr.hasNoConstantArguments r.varyingVariables) = true := by
  simp only [CalculusRule.hasNoConstantArguments, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantArguments), and_assoc]

theorem hasNoConstantArguments_undefinedOnBranchCutsOf {varying : List String} {F : Expr} (hF : F.hasNoConstantArguments varying = true) :
    ∀ {es : List Expr}, es.all (Expr.hasNoConstantArguments varying) = true →
      (undefinedOnBranchCutsOf F es).hasNoConstantArguments varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedOnBranchCutsOf, Expr.hasNoConstantArguments, h.1, hasNoConstantArguments_undefinedOnBranchCutsOf hF h.2]

theorem hasNoConstantArguments_undefinedAtZerosOf {varying : List String} {F : Expr} (hF : F.hasNoConstantArguments varying = true) :
    ∀ {es : List Expr}, es.all (Expr.hasNoConstantArguments varying) = true →
      (undefinedAtZerosOf F es).hasNoConstantArguments varying = true
  | [], _ => hF
  | e :: es, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [undefinedAtZerosOf, Expr.hasNoConstantArguments, h.1, hasNoConstantArguments_undefinedAtZerosOf hF h.2]

/-- The statement for one integrand from the one with principal values for roots only. -/
theorem holdsOnDomain_of_complexRoots {r : CalculusRule} {F : Expr} (hC : ∀ c ∈ r.conditions, c.hasNoConstantArguments = true)
    (hF : F.hasNoConstantArguments r.varyingVariables = true)
    (h : r.HoldsOnDomain J Q (HasValueOffCuts J Q .complexRoots r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complexRoots) F) :
    r.HoldsOnDomain J Q (HasValueOffCuts J Q .complex r.varyingVariables) (ConditionHoldsWithPrincipalValues J Q .complex) F :=
  holdsOnDomain_mono (fun _ => (hasValueOffCuts_complexRoots_iff hF).2)
    (fun c hm _ => (conditionHoldsWithPrincipalValues_complexRoots_iff (hC c hm)).2) (fun _ _ _ => hasValueOffCuts_of_complexRoots) h

/-- **The statement from the one with principal values for roots only.** -/
theorem holdsOnDomainOffBranchCuts_of_complexRoots {r : CalculusRule} (hb : r.hasNoConstantArguments = true)
    (h : r.HoldsOnDomainOffBranchCuts J Q (HasValueOffCuts J Q .complexRoots r.varyingVariables)
      (ConditionHoldsWithPrincipalValues J Q .complexRoots) r.offCutComplex) :
    r.HoldsOnDomainOffBranchCuts J Q (HasValueOffCuts J Q .complex r.varyingVariables)
      (ConditionHoldsWithPrincipalValues J Q .complex) r.offCutComplex := by
  simp only [CalculusRule.hasNoConstantArguments, Bool.and_eq_true, List.all_eq_true (p := Condition.hasNoConstantArguments)] at hb
  obtain ⟨⟨⟨hC, hF⟩, hes⟩, hex⟩ := hb
  have hcut := hasNoConstantArguments_undefinedOnBranchCutsOf hF hes
  exact holdsOnDomainOffBranchCuts_mono (fun _ => (hasValueOffCuts_complexRoots_iff hF).2)
    (fun _ => hasValueOffCuts_complexRoots_iff hcut)
    (fun _ => (hasValueOffCuts_complexRoots_iff (hasNoConstantArguments_undefinedAtZerosOf hcut hex)).2)
    (fun _ _ _ => hasValueOffCuts_of_complexRoots) (fun c hm _ => (conditionHoldsWithPrincipalValues_complexRoots_iff (hC c hm)).2)
    (fun _ _ _ => hasValueOffCuts_of_complexRoots) h

end

/-! ## Mathlib's `arctan` on its cuts -/

/-- At `i` and `-i`, where `arctan` has no value, Mathlib's formula gives 0. -/
theorem arctan_I_eq_zero : Complex.arctan Complex.I = 0 ∧ Complex.arctan (-Complex.I) = 0 := by
  constructor <;> simp [Complex.arctan, Complex.I_mul_I]

/-- Mathlib's `arctan` is not odd on its cuts: `arctan (-2 i)` and `arctan (2 i)` both have the real part `π / 2`. -/
theorem arctan_neg_two_mul_I_ne : Complex.arctan (-(2 * Complex.I)) ≠ -Complex.arctan (2 * Complex.I) := by
  have h1 : (1 + -(2 * Complex.I) * Complex.I) / (1 - -(2 * Complex.I) * Complex.I) = ((-3 : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + -(2 * Complex.I) * Complex.I = 3 by linear_combination (-2) * Complex.I_mul_I,
      show (1 : ℂ) - -(2 * Complex.I) * Complex.I = -1 by linear_combination 2 * Complex.I_mul_I]
    norm_num
  have h2 : (1 + 2 * Complex.I * Complex.I) / (1 - 2 * Complex.I * Complex.I) = ((-3⁻¹ : ℝ) : ℂ) := by
    rw [show (1 : ℂ) + 2 * Complex.I * Complex.I = -1 by linear_combination 2 * Complex.I_mul_I,
      show (1 : ℂ) - 2 * Complex.I * Complex.I = 3 by linear_combination (-2) * Complex.I_mul_I]
    norm_num
  have re : ∀ w : ℂ, (-Complex.I / 2 * w).re = w.im / 2 := fun w => by
    simp [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq]; ring
  intro h
  have h := congrArg Complex.re h
  rw [Complex.neg_re, Complex.arctan, Complex.arctan, h1, h2, re, re, Complex.log_im, Complex.log_im,
    Complex.arg_ofReal_of_neg (by norm_num), Complex.arg_ofReal_of_neg (by norm_num)] at h
  linarith [Real.pi_pos]

end OSR.FractionalPower

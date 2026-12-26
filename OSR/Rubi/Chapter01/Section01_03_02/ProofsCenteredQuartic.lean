module

public import OSR.FractionalPower.LiteralPowers
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules010To018
public import OSR.Toolkit.CenteredQuartic
import Mathlib.Tactic.TypeStar
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # The common normalization of §1.3.2 #10–13 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def centeredQuarticRule (general positive : Bool) : CalculusRule :=
  if general then
    if positive then rubi01_03_02Rule010QuadraticOverQuarticClosedForm
    else rubi01_03_02Rule012QuadraticOverQuarticClosedForm
  else
    if positive then rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm
    else rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm

/-- The centered integration variable is `x + shift`. -/
structure CenteredQuarticData (K : Type*) where
  shift : K
  k : K
  j : K
  l : K
  discr : K

def centeredQuarticData {K : Type*} [Field K] (general : Bool) (v : String → K) : CenteredQuarticData K :=
  let A := v "A"; let B := if general then v "B" else 0; let C := v "C"
  let c := v "c"; let d := v "d"; let e := v "e"
  let u := B / (2 * C)
  ⟨u, A / C - u ^ 2, d - 4 * e * u, c - 3 * d * u + 6 * e * u ^ 2,
    C * (2 * e * (B * d - 4 * A * e) + C * (d ^ 2 - 4 * c * e))⟩

def centeredQuarticDataExpr (general : Bool) : CenteredQuarticData Expr :=
  let M := Expr.app2 .mul; let A := Expr.app2 .add; let S := Expr.app2 .sub; let D := Expr.app2 .div
  let sq := fun x => Expr.pow x (.int 2)
  let a := Expr.var "A"; let b := if general then Expr.var "B" else .int 0; let C := Expr.var "C"
  let c := Expr.var "c"; let d := Expr.var "d"; let e := Expr.var "e"
  let u := D b (M (.int 2) C)
  ⟨u, S (D a C) (sq u), S d (M (M (.int 4) e) u), A (S c (M (M (.int 3) d) u)) (M (M (.int 6) e) (sq u)),
    M C (A (M (M (.int 2) e) (S (M b d) (M (M (.int 4) a) e))) (M C (S (sq d) (M (M (.int 4) c) e))))⟩

def centeredQuarticDenom {K : Type*} [Ring K] (v : String → K) (x : K) : K :=
  v "a" + v "b" * x + v "c" * x ^ 2 + v "d" * x ^ 3 + v "e" * x ^ 4

def centeredQuarticNumer {K : Type*} [Ring K] (general : Bool) (v : String → K) (x : K) : K :=
  v "A" + (if general then v "B" * x else 0) + v "C" * x ^ 2

/-- The two equalities from each source rule, in the common coefficient convention. -/
def CenteredQuarticConstraints {K : Type*} [Ring K] (general : Bool) (v : String → K) : Prop :=
  let A := v "A"; let B := if general then v "B" else 0; let C := v "C"
  let a := v "a"; let b := v "b"; let c := v "c"; let d := v "d"; let e := v "e"
  (B ^ 2 * d + 2 * C * (b * C + A * d) - 2 * B * (c * C + 2 * A * e) = 0) ∧
  (2 * B ^ 2 * c * C - 8 * a * C ^ 3 - B ^ 3 * d - 4 * A * B * C * d +
    4 * A * (B ^ 2 + 2 * A * C) * e = 0)

theorem centered_quartic_normalize {K : Type*} [Field K] [CharZero K] (general : Bool) (v : String → K)
    (hC : v "C" ≠ 0) (h : CenteredQuarticConstraints general v) :
    let p := centeredQuarticData general v
    (∀ x, centeredQuarticNumer general v x = v "C" * ((x + p.shift) ^ 2 + p.k)) ∧
    (∀ x, centeredQuarticDenom v x = centeredQuartic (v "e") p.j p.l p.k (x + p.shift)) ∧
    p.discr = v "C" ^ 2 * centeredQuarticDiscr (v "e") p.j p.l p.k := by
  let B := if general then v "B" else 0
  obtain ⟨hn, hd, hD⟩ := centered_quartic_coefficients (B := B) hC h.1 h.2
  exact ⟨fun x => by cases general <;> simpa [centeredQuarticNumer, centeredQuarticData, B] using hn x, hd, hD⟩

theorem centered_quartic_body_only_integer_exponents (general positive : Bool) :
    hasOnlyIntegerLiteralExponents (centeredQuarticRule general positive).body = true := by
  cases general <;> cases positive <;> rfl

section ReadRule

variable {K : Type} [NontriviallyNormedField K]

private theorem centered_int_four (I : FieldInterpretation K) : I.toInt? (4 : K) = some 4 := by
  exact (I.toInt?_eq _ _).2 (by norm_num)

/-- The body is defined exactly away from the quartic's zeros. -/
theorem centered_quartic_read_body (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (general positive : Bool) (v : String → K) (x : K) :
    let body := (centeredQuarticRule general positive).body
    let w := Function.update v "x" x
    (DefinedWithPowers I P w body ↔ centeredQuarticDenom v x ≠ 0) ∧
      evalWithPowers I P w body = centeredQuarticNumer general v x / centeredQuarticDenom v x := by
  have hn := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L
    (Function.update v "x" x) (centered_quartic_body_only_integer_exponents general positive)
  dsimp only
  rw [hn.1.1, hn.2.1]
  cases general <;> cases positive <;>
    simp [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
      rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
      rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, centeredQuarticDenom, centeredQuarticNumer,
      Defined, eval, centered_int_four, toInt_two I, toInt_neg_one I, zpow_natCast, div_eq_mul_inv]

private def centeredConditionLiteral : Condition → Bool
  | .eq a b | .ne a b | .gt a b => hasOnlyIntegerLiteralExponents a && hasOnlyIntegerLiteralExponents b
  | _ => false

private theorem centered_condition_read (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (v : String → K) (c : Condition)
    (h : centeredConditionLiteral c = true) : ConditionHoldsWithPowers I P v c ↔ c.Holds I v := by
  cases c <;> simp only [centeredConditionLiteral, Bool.and_eq_true, Bool.false_eq_true] at h
  all_goals
    obtain ⟨ha, hb⟩ := h
    obtain ⟨⟨va, -⟩, da, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L v ha
    obtain ⟨⟨vb, -⟩, db, -⟩ := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents L v hb
    simp only [ConditionHoldsWithPowers, Condition.Holds, va, vb, da, db]

/-- The sign restriction on the discriminant is the only difference between
rules #10/11 and #12/13 after centering. -/
theorem centered_quartic_read_conditions (I : FieldInterpretation K) {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (general positive : Bool) (v : String → K)
    (h : ∀ c ∈ (centeredQuarticRule general positive).conditions, ConditionHoldsWithPowers I P v c) :
    let D := (centeredQuarticData general v).discr
    v "C" ≠ 0 ∧ v "e" ≠ 0 ∧ v "a" ≠ 0 ∧ CenteredQuarticConstraints general v ∧
      (if positive then I.lt 0 D else I.lt D 0) := by
  have hLit : ∀ c ∈ (centeredQuarticRule general positive).conditions, centeredConditionLiteral c = true := by
    cases general <;> cases positive <;> decide
  have h₀ := fun c m => (centered_condition_read I L v c (hLit c m)).1 (h c m)
  clear h hLit
  cases general <;> cases positive <;>
    simp [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
      rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
      rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, centeredQuarticData,
      CenteredQuarticConstraints, Condition.Holds, Defined, eval, toInt_two I, zpow_natCast, sub_eq_add_neg] at h₀ ⊢
  · obtain ⟨h1, h2, hD, hC, ha, _, _, _, he⟩ := h₀
    refine ⟨hC, he, ha, ⟨Or.inr h1, ?_⟩, ?_⟩
    · linear_combination -8 * v "C" * h2
    · convert hD using 2; ring
  · obtain ⟨h1, h2, hD, hC, ha, _, _, _, he⟩ := h₀
    refine ⟨hC, he, ha, ⟨Or.inr h1, ?_⟩, ?_⟩
    · linear_combination -8 * v "C" * h2
    · convert hD using 2; ring
  · obtain ⟨h1, h2, hD, _, hC, ha, _, _, _, he⟩ := h₀
    refine ⟨hC, he, ha, ⟨?_, ?_⟩, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · exact hD
  · obtain ⟨h1, h2, hD, _, hC, ha, _, _, _, he⟩ := h₀
    refine ⟨hC, he, ha, ⟨?_, ?_⟩, ?_⟩
    · linear_combination h1
    · linear_combination h2
    · exact hD

end ReadRule

/-- Nondegenerate samples for both discriminant signs. The centered numerator is `y² + 2`. -/
def centeredQuarticSample {K : Type*} [Ring K] (general positive : Bool) (s : String) : K :=
  if s = "A" then (if general then 3 else 2)
  else if s = "B" then (if general then 2 else 0)
  else if s = "a" then (if general then (if positive then -1 else 1) else 4)
  else if s = "b" then (if general then (if positive then -2 else 2) else -4)
  else if s = "c" then (if general then (if positive then 8 else 10) else (if positive then -4 else -2))
  else if s = "d" then (if general then 6 else 2)
  else 1

end OSR.Rubi

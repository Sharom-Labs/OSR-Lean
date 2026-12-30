module

public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.QuadraticBinomialReductionCopies

@[expose] public section

/-! # Denominator charts for a quadratic times a radical -/

namespace OSR.Rubi.QuadraticAndRadicalWithoutResultant
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

inductive Form where
  | both | firstBinomial | secondBinomial

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev divE := Expr.app2 .div
abbrev powE := Expr.pow
abbrev squareExpr (a : Expr) := powE a (z 2)
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev d := v "d"
abbrev e := v "e"
abbrev f := v "f"
abbrev diff (x y : Expr) := add x (mul (z (-1)) y)
abbrev disc := add (squareExpr b) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev otherDisc := add (squareExpr e) (mul (mul (mul (z (-1)) (z 4)) d) f)
abbrev negAC := mul (mul (z (-1)) a) c

abbrev back := divE (sub x a) b
abbrev coordinate := add a (mul b x)

abbrev atInverse (secondBinomial : Bool) := if secondBinomial then add d (mul f (squareExpr back))
  else add (add d (mul e back)) (mul f (squareExpr back))

/-- When the first discriminant is nonzero, the denominator is either a
true quadratic or an invertible affine coordinate. -/
theorem affine_or_quadratic {K : Type} [Field K] {a b c : K}
    (hΔ : b^2-4*a*c ≠ 0) : c ≠ 0 ∨ (c = 0 ∧ b ≠ 0) := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact .inr ⟨rfl, fun hb => hΔ (by simp [hb])⟩
  · exact .inl hc

/-- The inverse affine map sends a substituted source point back to that
point exactly, so it preserves the radicand and its principal branch. -/
theorem back_at_coordinate {K : Type} [Field K] {a b t : K} (hb : b ≠ 0) :
    (a+b*t-a)/b = t := by
  field_simp [hb]
  ring


section
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K]
variable {I : FieldInterpretation K} {headPowers : PowerExtension I}

omit [CompleteSpace K] in
theorem evaluated_coordinate (env : String → K) (u : K) :
    evalWithPowers I headPowers (Function.update env "x" u) coordinate = env "a" + env "b"*u := by
  simp [coordinate, add, mul, a, b, x, v, evalWithPowers]

omit [CompleteSpace K] in
theorem evaluated_back (env : String → K) (hb : env "b" ≠ 0) (u : K) :
    evalWithPowers I headPowers (Function.update env "x" (env "a"+env "b"*u)) back = u := by
  simpa [back, divE, sub, x, a, b, v, evalWithPowers] using back_at_coordinate (a := env "a") (t := u) hb

end

noncomputable abbrev headField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
noncomputable abbrev headPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
abbrev C (E : HeadInterpretation ℂ) := (CoverageReading.complex E).condition
abbrev root₂ (r : Expr) := Expr.app2 .root r (z 2)

theorem sqrt_nonzero_of_base {u : ℂ} (h : u ≠ 0) : ComplexFunctions.sqrt u ≠ 0 := by
  have hs : ComplexFunctions.sqrt u ^ 2 = u := Complex.cpow_ofNat_inv_pow u 2
  intro hz
  exact h (by simpa [hz] using hs.symm)

theorem disc_read (E : HeadInterpretation ℂ) (env : String → ℂ) :
    evalWithPowers (headField E) (headPowers E) env disc = env "b"^2 - 4*env "a"*env "c" := by
  simp [disc, squareExpr, powE, b, a, c, v, z, mul, add, evalWithPowers, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, sub_eq_add_neg, neg_mul]

theorem sqrt_disc_test (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hΔ : env "b"^2-4*env "a"*env "c" ≠ 0) : C E env (.ne (root₂ disc) (z 0)) := by
  refine ⟨?_, trivial, ?_⟩
  · norm_num [C, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      root₂, disc, squareExpr, powE, b, a, c, v, z, mul, add, Expr.variesWith, Expr.varList,
      evalWithPowers, PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.closed]
  · have h := sqrt_nonzero_of_base hΔ
    rw [← disc_read E env] at h
    simpa [root₂, headField, headPowers, z, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using h

end OSR.Rubi.QuadraticAndRadicalWithoutResultant

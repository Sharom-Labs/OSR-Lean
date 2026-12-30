module

public import OSR.Toolkit.VariantCoverage
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section
noncomputable section

/-! # Local coordinate changes for quadratic-radical denominators

An affine denominator with nonzero slope can be used as the integration
coordinate. The inverse map preserves the nearby radicand value and so
preserves the chosen root and its domain. A quadratic chart can instead use
the principal square root of its nonzero constant discriminant.
-/

namespace OSR.Toolkit.QuadraticRadicalCharts
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

inductive Form where
  | both | firstBinomial | secondBinomial

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 BinaryOperation.add
abbrev sub := Expr.app2 BinaryOperation.sub
abbrev mul := Expr.app2 BinaryOperation.mul
abbrev divE := Expr.app2 BinaryOperation.div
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
variable {K : Type} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

theorem evaluated_coordinate (env : String → K) (u : K) :
    evalWithPowers I P (Function.update env "x" u) coordinate = env "a" + env "b"*u := by
  simp [coordinate, add, mul, a, b, x, v, evalWithPowers]

theorem evaluated_back (env : String → K) (hb : env "b" ≠ 0) (u : K) :
    evalWithPowers I P (Function.update env "x" (env "a"+env "b"*u)) back = u := by
  simpa [back, divE, sub, x, a, b, v, evalWithPowers] using back_at_coordinate (a := env "a") (t := u) hb

end

/-- The singleton substitution chain rule on an explicit local domain. -/
theorem substitution_on_domain_of_local {𝕜 : Type} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x n : String} {cs : List Condition}
    {F G H g : Expr} {r : CalculusRule}
    {D : (String → 𝕜) → Expr → Prop} {C : (String → 𝕜) → Condition → Prop}
    (hr : r.shape = .antiderivSubst) (hx : r.x = x) (hc : r.conditions = cs)
    (hG : r.result = G) (hi : r.integrals = [(n, H)]) (hs : r.substs = [(n, g)])
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, C env c) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, D (Function.update env x v) F) → ∃ c g' : 𝕜,
        (∀ᶠ v in 𝓝 t, D (Function.update env x v) g) ∧
        HasStrictDerivAt (fun v => evalWithPowers I P (Function.update env x v) g) g' t ∧ g' ≠ 0 ∧
        (∀ᶠ v in 𝓝 t, D
          (Function.update env x (evalWithPowers I P (Function.update env x v) g)) H) ∧
        evalWithPowers I P (Function.update env x t) F = c * (evalWithPowers I P
          (Function.update env x (evalWithPowers I P (Function.update env x t) g)) H * g') ∧
        ∀ (Φ : String → 𝕜 → 𝕜) (v : 𝕜),
          D (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G ∧
          evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [n] [(n, g)] Φ x v) G =
            c * Φ n (evalWithPowers I P (Function.update env x v) g)) :
    r.HoldsOnDomain I P D C F := by
  simp only [CalculusRule.HoldsOnDomain, hr, hx, hc, hG, hi, hs]
  intro env hcs t hF
  obtain ⟨c, g', hg, hd, hg', hH, hFt, hG⟩ := h env hcs t hF
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(n, g)] x n v = evalWithPowers I P (Function.update env x v) g :=
    fun v => by simp [substitutedValueAtWithPowers]
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨.of_forall fun v => (hG Φ v).1, ?_⟩⟩
  · obtain rfl : i = (n, H) := by simpa using hi
    refine ⟨hg.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact hv
    · simp only [hat]
      rw [← hd.map_nhds_eq hg']
      exact hH
  · have hΦ := hΦ (n, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hd.hasDerivAt).const_mul c
    rw [← hFt] at this
    exact this.congr_of_eventuallyEq (.of_forall fun v => (hG Φ v).2)

abbrev complexInterpretation (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
abbrev complexPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
abbrev C (E : HeadInterpretation ℂ) := (CoverageReading.complex E).condition
abbrev root₂ (r : Expr) := Expr.app2 BinaryOperation.root r (z 2)

theorem sqrt_nonzero_of_base {u : ℂ} (h : u ≠ 0) : ComplexFunctions.sqrt u ≠ 0 :=
  mt (complex_sqrt_eq_zero _).1 h

theorem disc_read (E : HeadInterpretation ℂ) (env : String → ℂ) :
    evalWithPowers (complexInterpretation E) (complexPowers E) env disc = env "b"^2 - 4*env "a"*env "c" := by
  simp [disc, squareExpr, powE, b, a, c, v, z, mul, add, evalWithPowers, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, eval_int_two_pow, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, sub_eq_add_neg, neg_mul]

theorem sqrt_disc_test (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hΔ : env "b"^2-4*env "a"*env "c" ≠ 0) : C E env (.ne (root₂ disc) (z 0)) := by
  refine ⟨?_, trivial, ?_⟩
  · norm_num [C, CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts,
      root₂, disc, squareExpr, powE, b, a, c, v, z, mul, add, Expr.variesWith, Expr.varList,
      evalWithPowers, PrincipalDomain.complex, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
      intValue?_eq_some_iff, Expr.closed, PowerExtension.complexWithHeads, Complex.cpow_natCast]
  · have h := sqrt_nonzero_of_base hΔ
    rw [← disc_read E env] at h
    simpa [complexInterpretation, complexPowers, root₂, z, evalWithPowers, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex] using h

end OSR.Toolkit.QuadraticRadicalCharts

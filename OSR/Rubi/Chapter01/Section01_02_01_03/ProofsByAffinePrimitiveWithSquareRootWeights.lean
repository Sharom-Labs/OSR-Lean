module

public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsAtSharedAffineRoots
public import OSR.Rubi.Chapter01.Section01_02_01_03.ProofsOfTrinomialReductionsAtProportionalLinears
public import OSR.Toolkit.ReductionFormula
public import OSR.Toolkit.VariantCoverage
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ComplexSquareRoots

@[expose] public section

/-! # Raising an affine power with an unchanged square-root weight

Use the primitive of the affine power for integration by parts. This avoids both
resultants in the written reductions, including when all three bases share a root.
-/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace SquareRootWeight

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev inv (a : Expr) := a.pow (z (-1))
abbrev sqrt (a : Expr) := Expr.app2 .root a (z 2)
abbrev x := v "x"
abbrev firstBase := add (v "d") (mul (v "e") x)
abbrev numeratorBase := add (v "f") (mul (v "g") x)
abbrev quadraticBase := add (add (v "a") (mul (v "b") x)) (mul (v "c") (x.pow (z 2)))
abbrev m := v "m"
abbrev rate := mul (v "e") (add m (z 1))
abbrev conditions : List Condition := [.ne rate (z 0), .or (.ne (v "f") (z 0)) (.ne (v "g") (z 0))]
abbrev body (numerator : Bool) :=
  if numerator then mul (mul (firstBase.pow m) (sqrt numeratorBase)) (inv (sqrt quadraticBase))
  else mul (firstBase.pow m) (inv (mul (sqrt numeratorBase) (sqrt quadraticBase)))
abbrev raised (numerator : Bool) :=
  if numerator then mul (mul (firstBase.pow (add m (z 1))) (sqrt numeratorBase)) (inv (sqrt quadraticBase))
  else mul (firstBase.pow (add m (z 1))) (inv (mul (sqrt numeratorBase) (sqrt quadraticBase)))
abbrev result (numerator : Bool) := add (mul (inv rate) (raised numerator)) (mul (z (-1)) (v "I1"))
abbrev residual (numerator : Bool) := mul (mul (inv rate) (raised numerator))
  (mul (inv (z 2))
    (add (mul (z (if numerator then 1 else -1)) (mul (v "g") (inv numeratorBase)))
      (mul (z (-1)) (mul (add (v "b") (mul (mul (z 2) (v "c")) x)) (inv quadraticBase)))))

private def template (numerator : Bool) : CalculusRule :=
  { rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction with
    result := result numerator, integrals := [("I1", residual numerator)] }

variable {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I}

local macro "read_roots" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp only [body, raised, result, residual, conditions, rate, v, z, add, mul, inv, sqrt, firstBase, numeratorBase, quadraticBase, x, m,
    Bool.false_eq_true, false_and, false_or, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined,
    exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true,
    Function.update_of_ne, Function.update_self, ite_true, ite_false, true_and, and_true,
    Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and,
    Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc, forall_const, forall_true_left,
    zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] $loc)

/-- The only derivative of a numerator root here is at a nonzero radicand:
    a moving affine radicand cannot vanish inside its local root domain. -/
theorem sound (L : InterpretationLaws I P) (E : QuadraticRadicandNonzeroLaw I) (numerator : Bool) :
    ReductionHoldsForAllExponents I P "x" conditions (body numerator) (result numerator)
      [("I1", residual numerator)] := by
  cases numerator <;> first
  | refine L.reduction_holds_near_point (derivative% (template false)) rfl (by decide) fun env hc t hF hN => ?_
  | refine L.reduction_holds_near_point (derivative% (template true)) rfl (by decide) fun env hc t hF hN => ?_
  all_goals
    read_roots at hc hF hN ⊢
    generalize env "d" = d, env "e" = e, env "m" = k, env "f" = f, env "g" = g,
      env "a" = a, env "b" = b, env "c" = c at *
    obtain ⟨hr, hf⟩ := hc
    have hp := hF.1
    have hNroot : I.rootDefined (f + g * t) 2 := by first | exact hF.2.1.1 | exact hF.1.2
    have hQroot : I.rootDefined (a + b * t + c * t ^ 2) 2 := by first | exact hF.2.1.2 | exact hF.2.1
    have hp : P.powDefined (d + e * t) k := by first | exact hp | exact hp.1
    have hqroot : I.root (a + b * t + c * t ^ 2) 2 ≠ 0 := by
      first | exact right_ne_zero_of_mul hF.2.2 | exact hF.2.2
    have hn : f + g * t ≠ 0 := by
      by_cases hg : g = 0
      · simpa [hg] using hf.resolve_right (not_not_intro hg)
      · exact fun h => E.quadratic f g 0 t
          (hN.mono fun u hu => by
            simp only [zero_mul, add_zero]
            first | exact hu.2.1.1 | exact hu.1.2) (by simpa using hg) (by simpa using h)
    have hq := L.ne_zero_of_root_ne_zero hQroot hqroot
    have hnroot := L.root_ne_zero hNroot hn
    have hp1 := L.shift (v := d + e * t) (e := k + 1) (r := P.pow (d + e * t) k * (d + e * t)) 1 1
      hp rfl (by push_cast; ring) (by simp)
    simp [hp1.1, hp1.2, hNroot, hQroot, hn, hq, hqroot,
      mul_ne_zero hnroot hqroot, hr]
    generalize f + g * t = u at hn hnroot ⊢
    generalize a + b * t + c * t ^ 2 = w at hq hqroot ⊢
    generalize I.root u 2 = U at hnroot ⊢
    generalize I.root w 2 = W at hqroot ⊢
    generalize er : e * (k + 1) = r at hr ⊢
    field_simp [hr, hn, hq, hnroot, hqroot]
    subst r
    field_simp [left_ne_zero_of_mul hr, right_ne_zero_of_mul hr]; ring

end SquareRootWeight

/-- Raise the affine order by integrating it first; keep the original roots. -/
def rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive : CalculusRule :=
  { rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted with
    id := rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction.id ++ "ByAffinePrimitive"
    conditions := SquareRootWeight.conditions
    result := SquareRootWeight.result false
    integrals := [("I1", SquareRootWeight.residual false)] }

theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive_holds_real :
    rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (SquareRootWeight.sound InterpretationLaws.real .real false)

theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive_holds_complex :
    rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (SquareRootWeight.sound InterpretationLaws.complex .complex false)

/-- Raise the affine order by integrating it first; keep the original roots. -/
def rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive : CalculusRule :=
  { rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted with
    id := rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction.id ++ "ByAffinePrimitive"
    conditions := SquareRootWeight.conditions
    result := SquareRootWeight.result true
    integrals := [("I1", SquareRootWeight.residual true)] }

theorem rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive_holds_real :
    rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (SquareRootWeight.sound InterpretationLaws.real .real true)

theorem rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive_holds_complex :
    rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (SquareRootWeight.sound InterpretationLaws.complex .complex true)


private theorem regular_sample_real : ∀ᶠ u : ℝ in 𝓝 0,
    0 < 1 + u ∧ 0 < 1 + u + u ^ 2 := by
  have hN : ContinuousAt (fun u : ℝ => 1 + u) 0 := by fun_prop
  have hQ : ContinuousAt (fun u : ℝ => 1 + u + u ^ 2) 0 := by fun_prop
  exact (hN.eventually (lt_mem_nhds (by norm_num))).and (hQ.eventually (lt_mem_nhds (by norm_num)))

private theorem regular_sample_complex : ∀ᶠ u : ℂ in 𝓝 0,
    1 + u ∈ Complex.slitPlane ∧ 1 + u + u ^ 2 ∈ Complex.slitPlane := by
  have hN : ContinuousAt (fun u : ℂ => 1 + u) 0 := by fun_prop
  have hQ : ContinuousAt (fun u : ℂ => 1 + u + u ^ 2) 0 := by fun_prop
  exact (hN.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))).and
        (hQ.eventually (Complex.isOpen_slitPlane.mem_nhds (by simp)))

open SquareRootWeight in
local macro "read_chart" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| norm_num [$ts,*, CoverageReading.real, CoverageReading.complex, ConditionHoldsWithPrincipalValues,
    HasValueOffCuts, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
    PowerExtension.real, PowerExtension.complexWithHeads, PowerExtension.complex, conditions, rate,
    v, z, add, mul, m, Expr.closed, Expr.variesWith, Expr.varList, CalculusRule.residualIntegralHoles,
    CalculusRule.varyingVariables, PrincipalDomain.complex, intValue?_eq_some_iff, Function.update] $loc)

theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted []
      [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive] .real := by
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, env] at ⊢
  · filter_upwards [regular_sample_real] with u hu
    obtain ⟨hN, hQ⟩ := hu
    read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, hN, hQ, hN.le, hQ.le, hN.ne', hQ.ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    have hg := ht.1 (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    have horder := ht.1 (.ge (.int (-2)) (.var "m")) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    read_chart [SquareRootWeight.v] at he hg horder
    have hm : env "m" + 1 ≠ 0 := by
      intro hm
      rcases horder with h | h <;> linarith
    refine ⟨rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive, by simp, ?_, ht.2⟩
    read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive, mul_ne_zero he hm, hg] at ⊢

theorem rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted []
      [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive] .complex := by
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, env] at ⊢
  · filter_upwards [regular_sample_complex] with u hu
    obtain ⟨hN, hQ⟩ := hu
    read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReduction, env, hN, hQ, Complex.slitPlane_ne_zero hN, Complex.slitPlane_ne_zero hQ, complex_sqrt_eq_zero] at ⊢
  · intro E _ env t ht
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    have hg := ht.1 (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    have horder := ht.1 (.ge (.int (-2)) (.var "m")) (by simp [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionAsPrinted])
    read_chart [SquareRootWeight.v] at he hg horder
    have hm : env "m" + 1 ≠ 0 := by
      intro hm
      have hr := congrArg Complex.re hm
      norm_num at hr
      rcases horder with h | h
      · linarith [h.2]
      · have hRe := congrArg Complex.re h
        norm_num at hRe
        linarith
    refine ⟨rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive, by simp, ?_, ht.2⟩
    read_chart [rubi01_02_01_03Rule105LinearPowerOverProductOfSqrtLinearAndSqrtQuadraticReductionByAffinePrimitive, mul_ne_zero he hm, hg] at ⊢

theorem rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted []
      [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive] .real := by
  let env : String → ℝ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted, env] at ⊢
  · filter_upwards [regular_sample_real] with u hu
    obtain ⟨hN, hQ⟩ := hu
    read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction, env, hN, hQ, hN.le, hQ.le, hN.ne', hQ.ne'] at ⊢
  · intro E _ env t ht
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    have hg := ht.1 (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    have horder := ht.1 (.ge (.int (-2)) (.var "m")) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    read_chart [SquareRootWeight.v] at he hg horder
    have hm : env "m" + 1 ≠ 0 := by
      intro hm
      rcases horder with h | h <;> linarith
    refine ⟨rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive, by simp, ?_, ht.2⟩
    read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive, mul_ne_zero he hm, hg] at ⊢

theorem rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted []
      [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive] .complex := by
  let env : String → ℂ := fun s => if s = "m" then -2 else 1
  refine ⟨by simp, ?_, ⟨.none, env, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, rfl, rfl⟩
  · read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted, env] at ⊢
  · filter_upwards [regular_sample_complex] with u hu
    obtain ⟨hN, hQ⟩ := hu
    read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted, rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReduction, env, hN, hQ, Complex.slitPlane_ne_zero hN, Complex.slitPlane_ne_zero hQ, complex_sqrt_eq_zero] at ⊢
  · intro E _ env t ht
    have he := ht.1 (.ne (.var "e") (.int 0)) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    have hg := ht.1 (.ne (.var "g") (.int 0)) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    have horder := ht.1 (.ge (.int (-2)) (.var "m")) (by simp [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionAsPrinted])
    read_chart [SquareRootWeight.v] at he hg horder
    have hm : env "m" + 1 ≠ 0 := by
      intro hm
      have hr := congrArg Complex.re hm
      norm_num at hr
      rcases horder with h | h
      · linarith [h.2]
      · have hRe := congrArg Complex.re h
        norm_num at hRe
        linarith
    refine ⟨rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive, by simp, ?_, ht.2⟩
    read_chart [rubi01_02_01_03Rule109LinearPowerTimesSqrtLinearOverSqrtQuadraticReductionByAffinePrimitive, mul_ne_zero he hm, hg] at ⊢

end OSR.Rubi

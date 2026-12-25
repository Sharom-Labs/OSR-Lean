module

public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules002To056
import Mathlib.Data.String.Basic
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.General

@[expose] public section
noncomputable section

/-! # Rubi section 1.1.2.3: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample
local macro "real_near" h:ident : tactic =>
  `(tactic| (obtain ⟨⟨_, _, _⟩, _, _, _, _⟩ := $h
             (repeat' apply And.intro) <;> first
              | nlinarith
              | exact Or.inl (RealCounterexample.real_root_ne_zero (by nlinarith))
              | exact Or.inl (by nlinarith)
              | positivity))

/-- 1.1.3.3 #49 fails over `ℝ` at `c = -1`, `d = 4`, with `1` for every other parameter: the
integrand is defined near `x = 1`, and the result is not defined at `x = 1`. -/
theorem rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting_not_holds_real : ¬rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting.HoldsForAllExponents .real := by
  intro h
  obtain ⟨Φ, hΦ⟩ := RealCounterexample.exists_result_defined_at_one
    rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting h (by simp [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, List.lookup])
    (fun s => if s = "c" then -1 else if s = "d" then 4 else 1)
    (by real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting])
    (fun v h1 h2 => by
      have h0 : 0 < v := by linarith
      real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting, h0, h0.ne', pow_pos h0 2, Toolkit.real_pow_four v]
      have hn := Toolkit.power_bounds_near_one h1 h2
      real_near hn)
  real_defined [rubi01_01_02_03Rule055SqrtQuadraticBinomialOverSqrtQuadraticBinomialRewriting] at hΦ

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.1.2.3 #68: rewriting as the same integral. -/
theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.conditions
      rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.body rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.result
      rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.integrals := by
  intro env hcs t hF
  simp [rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "n" = n, env "p" = p, env
    "q" = q at *
  simp only [K.pow_two] at *
  tauto

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_real : rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .real :=
  rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_complex : rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated.HoldsForAllExponents .complex :=
  rubi01_01_02_03Rule056TwoQuadraticBinomialPowersUnevaluated_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex

end

end OSR.Rubi

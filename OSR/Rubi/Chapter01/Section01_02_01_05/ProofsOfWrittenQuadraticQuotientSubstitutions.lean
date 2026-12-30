module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules028To041WithPowersOfQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_05.StatedRules042To058WithPowersOfLinear
public import OSR.Toolkit.VariantCoverage
public import OSR.Rubi.Chapter01.Section01_02_01_05.ProofsSubstitutions
import OSR.FractionalPower.RealCounterexample
import OSR.Toolkit.ComplexSquareRoots
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.UndefinedWrittenResult

@[expose] public section

/-! # Regular sources sent to undefined substitution expressions

One written coordinate needs a constant radical absent over the reals.
The other can have a regular coordinate but an identically zero residual
reciprocal denominator along that coordinate.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

/-- Read the original coordinate with only its written selectors. -/
def rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    conditions := .ne (.app2 .add (.pow (.var "b") (.int 2))
      (.app2 .mul (.app2 .mul (.int (-4)) (.var "a")) (.var "c"))) (.int 0) ::
      rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution.conditions.take 4 }


/-- With both quadratics equal to `1+x+x²`, the source is regular near `0`.
The literal substitution requires the real square root of `−3`. -/
theorem rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  let env : String → ℝ := fun _ => 1
  refine not_holdsOnDomain_of_substitution_auxiliary_undefined (r := rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted) rfl env 0 ?_ ?_
    (rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted).integrals.head! (by simp [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, List.head!])
    ((rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted).substs.head!).2 rfl ?_
  · real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, env, FieldInterpretation.real, PowerExtension.real]
  · have hQ : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + v + v ^ 2 := by
      have h : ContinuousAt (fun v : ℝ => 1 + v + v ^ 2) 0 := by fun_prop
      exact h.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hQ] with v hv
    real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, env, Function.update, hv, hv.ne', (Real.sqrt_pos.2 hv).ne']
  · real_defined [rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule039XOverProductOfQuadraticAndSqrtQuadraticSubstitution, env, List.head!, FieldInterpretation.real, PowerExtension.real]

/-- Read the original residual without requiring the substituted divisor to be nonzero. -/
def rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted : CalculusRule :=
  { rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution with
    id := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.id ++ "AsPrinted"
    conditions := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.conditions.take 4 }


private def witness43 {𝕜 : Type} [Field 𝕜] (s : String) : 𝕜 := if s = "e" then -2 else 1

private theorem sample43_real : ∀ᶠ v : ℝ in 𝓝 0, 0 < 1 + -(2 * v) + v ^ 2 :=
  (show ContinuousAt (fun v : ℝ => 1 + -(2 * v) + v ^ 2) 0 by fun_prop).eventually
    (lt_mem_nhds (by norm_num))

private theorem sample43_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + -(2 * v) + v ^ 2 ∈ Complex.slitPlane :=
  (show ContinuousAt (fun v : ℂ => 1 + -(2 * v) + v ^ 2) 0 by fun_prop).eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp))

private theorem binom43_complex : ∀ᶠ v : ℂ in 𝓝 0, 1 + v ^ 2 ≠ 0 :=
  (show ContinuousAt (fun v : ℂ => 1 + v ^ 2) 0 by fun_prop).eventually_ne (by simp)

/-- At `0` the coordinate is `1`, and the new denominator is `2 − 2·1² = 0`. -/
theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted_not_holds_real :
    ¬ rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .real := by
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted) rfl witness43 0 ?_ ?_
    (rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted).integrals.head! (by simp [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, List.head!]) ?_
  · real_defined [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, witness43, FieldInterpretation.real, PowerExtension.real]
  · filter_upwards [sample43_real] with v hv
    have hb : 0 < 1 + v ^ 2 := by positivity
    real_defined [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, witness43, Function.update, hv, hv.ne', hb.ne', (Real.sqrt_pos.2 hv).ne']
  · real_defined [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, witness43, List.head!, Function.update, FieldInterpretation.real, PowerExtension.real]

local macro "read_complex" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| norm_num [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, witness43, HasValueOffCuts, ConditionHoldsWithPrincipalValues,
    evalWithPowers, substitutedValueAtWithPowers, Expr.closed, Expr.variesWith, Expr.varList,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex,
    FieldInterpretation.complex, PowerExtension.complex, Complex.cpow_natCast, Complex.cpow_neg_one,
    Function.update, List.lookup, List.head!, $ts,*])

/-- The same regular source and zero residual denominator occur off the complex cuts. -/
theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted.HoldsForAllExponents .complex := by
  refine not_holdsOnDomain_of_substitution_residual_undefined (r := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted) rfl witness43 0 ?_ ?_
    (rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted).integrals.head! (by simp [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted, rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution, List.head!]) ?_
  · read_complex [complex_sqrt_one]
  · filter_upwards [sample43_complex, binom43_complex] with v hv hb
    have hq0 := Complex.slitPlane_ne_zero hv
    read_complex [hv, hb, hq0, complex_sqrt_eq_zero, intValue?_eq_some_iff]
  · read_complex [complex_sqrt_one]

/-! ## The stationary substitution chart

When the omitted divisor vanishes, the radicand is proportional to the
square of the affine numerator of the coordinate. Extract the coordinate
itself as a locally constant coefficient. The residual is rational, with
separate simple rational terms for the original binomial and the affine
factor of the square. The coefficient keeps the source square root, so no
choice of its sign is required.
-/

namespace StationaryQuadraticQuotient

local infixl:65 " +ₑ " => Expr.app2 BinaryOperation.add
local infixl:70 " *ₑ " => Expr.app2 BinaryOperation.mul
local infixl:70 " /ₑ " => Expr.app2 BinaryOperation.div

abbrev a := Expr.var "a"
abbrev c := Expr.var "c"
abbrev d := Expr.var "d"
abbrev e := Expr.var "e"
abbrev f := Expr.var "f"
abbrev g := Expr.var "g"
abbrev h := Expr.var "h"
abbrev x := Expr.var "x"
abbrev x₂ := Expr.pow x (.int 2)
abbrev affine := a *ₑ h +ₑ .int (-1) *ₑ g *ₑ c *ₑ x
abbrev quad := d +ₑ e *ₑ x +ₑ f *ₑ x₂
abbrev binom := a +ₑ c *ₑ x₂
abbrev stationary := a *ₑ e *ₑ h +ₑ .int 2 *ₑ c *ₑ d *ₑ g
abbrev coeff := affine /ₑ .app2 .root quad (.int 2)
abbrev residual := g /ₑ (a *ₑ affine) +ₑ x /ₑ (a *ₑ binom)

/-- The two parameter identities imply that the radicand is a scaled square. -/
private theorem scaled_square {𝕜 : Type} [Field 𝕜] [CharZero 𝕜]
    {a c d e f g h : 𝕜} (hg : g ≠ 0)
    (hR : a * h ^ 2 * e + 2 * g * h * (c * d + -1 * a * f) + -1 * g ^ 2 * c * e = 0)
    (hK : a * e * h + 2 * c * d * g = 0) (v : 𝕜) :
    (a * h)^2 * (d + e*v + f*v^2) = d * (a*h + -1*g*c*v)^2 := by
  have hd : -2*a*f*g*h - g^2*c*e = 0 := by linear_combination hR - h*hK
  have he : (-2*g) * (a^2*h^2*f - d*g^2*c^2) = 0 := by
    linear_combination a*h*hd + g^2*c*hK
  have hf := (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) hg)
  linear_combination a*h*v*hK + v^2*hf

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem local_coefficient (L : InterpretationLaws I P) {A Q : 𝕜 → 𝕜} {t d k : 𝕜}
    (hd : d ≠ 0) (hk : k ≠ 0) (hA : ContinuousAt A t) (hQ : ContinuousAt Q t)
    (hSq : ∀ v, k * Q v = d * A v ^ 2)
    (hR : ∀ᶠ v in 𝓝 t, I.rootDefined (Q v) 2 ∧ Q v ≠ 0) :
    HasDerivAt (fun v => A v / I.root (Q v) 2) 0 t := by
  have h := hR.self_of_nhds
  have hS := L.continuousAt_root_comp hQ h
  have hn := L.root_ne_zero h.1 h.2
  refine (hasDerivAt_const t (A t / I.root (Q t) 2)).congr_of_eventuallyEq
    (eventually_const_of_sq (hA.div hS hn) (div_ne_zero hk hd) ?_)
  filter_upwards [hR] with v hv
  rw [div_pow, L.root_sq _ hv.1, div_eq_div_iff hv.2 hd, mul_comm (A v ^ 2), ← hSq]

end StationaryQuadraticQuotient

open StationaryQuadraticQuotient (coeff residual stationary scaled_square local_coefficient)

/-- Replace the stationary substitution by a locally constant factor times a rational residual. -/
def rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate : CalculusRule :=
  { rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted with
    id := rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution.id ++ "AtStationaryCoordinate"
    shape := .antiderivRec
    conditions := .eq stationary (.int 0) :: rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted.conditions
    result := .app2 .mul coeff (.var "I1")
    integrals := [("I1", residual)]
    substs := [] }

local notation "stationary43" => rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate

private theorem stationary43_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" (stationary43).conditions (stationary43).body
      (stationary43).result (stationary43).integrals := by
  refine L.reduction_holds_of_factor_derivative_zero (by decide) fun env hc t hF => ?_
  simp only [rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate,
    rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted,
    rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution,
    StationaryQuadraticQuotient.coeff, StationaryQuadraticQuotient.residual, StationaryQuadraticQuotient.stationary,
    StationaryQuadraticQuotient.affine, StationaryQuadraticQuotient.quad, StationaryQuadraticQuotient.binom,
    StationaryQuadraticQuotient.a, StationaryQuadraticQuotient.c, StationaryQuadraticQuotient.d,
    StationaryQuadraticQuotient.e, StationaryQuadraticQuotient.f, StationaryQuadraticQuotient.g,
    StationaryQuadraticQuotient.h, StationaryQuadraticQuotient.x, StationaryQuadraticQuotient.x₂,
    List.take_succ_cons, List.take_zero] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "g" = g, env "h" = h at hc hF ⊢
  obtain ⟨hK, hR, ha, hg, hh⟩ := hc
  let Q := fun v : 𝕜 => d + e*v + f*v^2
  let A := fun v : 𝕜 => a*h + -1*g*c*v
  let B := fun v : 𝕜 => a + c*v^2
  have hSq : ∀ v, (a*h)^2 * Q v = d * A v ^ 2 := scaled_square hg hR hK
  have hnear : ∀ᶠ v in 𝓝 t, I.rootDefined (Q v) 2 ∧ Q v ≠ 0 ∧ B v ≠ 0 := by
    filter_upwards [hF] with v hv
    obtain ⟨hD, hN⟩ := hv
    have hs := L.root_sq _ hD
    refine ⟨hD, fun hz => hN ?_, fun hz => hN (by simp [B, hz])⟩
    rw [pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0) |>.1 (hs.trans hz), mul_zero]
  obtain ⟨hD, hN, hb⟩ := hnear.self_of_nhds
  have hk : (a*h)^2 ≠ 0 := pow_ne_zero _ (mul_ne_zero ha hh)
  have hdA := mul_ne_zero hk hN
  rw [hSq] at hdA
  obtain ⟨hd, hA₂⟩ := mul_ne_zero_iff.1 hdA
  have hA : A t ≠ 0 := fun hz => hA₂ (by simp [hz])
  have hS := L.root_ne_zero hD hN
  have hC := local_coefficient L hd hk (by dsimp [A]; fun_prop) (by dsimp [Q]; fun_prop)
    hSq (hnear.mono fun _ h => ⟨h.1, h.2.1⟩)
  have lit : ∃ n : ℤ, I.toInt? 2 = some n ∧ (n < 0 → t ≠ 0) :=
    ⟨2, (I.toInt?_eq _ _).2 (by norm_num), by omega⟩
  simp only [L.pow.pow_two, lit, true_or, true_and, L.pow.pow_neg_one] at ⊢
  refine ⟨⟨mul_ne_zero ha hA, mul_ne_zero ha hb⟩, ⟨hD, hS⟩, hC, ?_⟩
  change (A t / I.root (Q t) 2) * (g / (a * A t) + t / (a * B t)) =
    (g + h * t) * (B t * I.root (Q t) 2)⁻¹
  field_simp [ha, hA, hb, hS]
  dsimp [A, B]
  ring

theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate_holds_real :
    rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate.HoldsForAllExponents .real :=
  .of_off_all_cuts_real (stationary43_of_laws InterpretationLaws.real)

theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate_holds_complex :
    rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAtStationaryCoordinate.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) (stationary43_of_laws InterpretationLaws.complex)

local notation "base43" => rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution
local notation "written43" => rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted

private theorem quadraticQuotient43_cases {𝕜 : Type} [NontriviallyNormedField 𝕜] {S : CoverageReading 𝕜}
    (u : (String → 𝕜) → 𝕜)
    (hz : ∀ env, u env = 0 → S.condition env (.eq stationary (.int 0)))
    (hn : ∀ env, u env ≠ 0 → S.condition env (.ne stationary (.int 0)))
    (hcuts : S.cuts base43 = [] ∧ S.cuts stationary43 = [])
    (hD : S.defined stationary43 = S.defined written43 ∧ S.defined base43 = S.defined written43) :
    S.CoversAt written43 [stationary43, base43] := by
  refine CoverageReading.coversAt_of_eq_or_ne u ?_ ?_
  · intro env t h he
    refine ⟨?_, ?_⟩
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hz env he
      · exact h.1 g hg
    · simp only [hcuts.2]
      change ∀ᶠ v in 𝓝 t, S.defined stationary43 (Function.update env "x" v) (written43).body
      rw [hD.1]
      exact h.2
  · intro env t h he
    refine ⟨?_, ?_⟩
    · have hTests : (base43).conditions = (written43).conditions ++ [.ne stationary (.int 0)] := rfl
      intro g hg
      rw [hTests, List.mem_append, List.mem_singleton] at hg
      rcases hg with hg | rfl
      · exact h.1 g hg
      · exact hn env he
    · simp only [hcuts.1]
      change ∀ᶠ v in 𝓝 t, S.defined base43 (Function.update env "x" v) (written43).body
      rw [hD.2]
      exact h.2

/-- The two result formulas cover the original real selectors, including the stationary coordinate. -/
theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants written43 [] [stationary43, base43] .real := by
  refine ⟨by simp, ?_, ⟨.none, witness43, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · real_defined [CoverageReading.real, witness43, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution]
  · filter_upwards [sample43_real] with v hv
    have hb : 0 < 1 + v ^ 2 := by positivity
    real_defined [CoverageReading.real, witness43, hv, hv.ne', hb.ne', (Real.sqrt_pos.2 hv).ne',
      Function.update, PowerExtension.realWithHeads, PowerExtension.real, FieldInterpretation.withHeadInterpretation,
      rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitution]
  · intro E _
    refine quadraticQuotient43_cases
      (fun env => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env stationary)
      ?_ ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ <;> intro env h <;>
        simpa only [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, stationary,
          evalWithPowers, Int.cast_zero, true_and] using h

/-- The same literal selector split covers the original complex source off its cuts. -/
theorem rubi01_02_01_05Rule043LinearOverProductOfQuadraticBinomialAndSqrtQuadraticSubstitutionAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants written43 [] [stationary43, base43] .complex := by
  refine ⟨by simp, ?_, ⟨.none, witness43, 0, by simp [HeadInterpretation.Admits], ?_, ?_⟩, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro r (rfl | rfl) <;> exact ⟨rfl, rfl, rfl⟩
  · read_complex [CoverageReading.complex, FieldInterpretation.withHeadInterpretation]
  · filter_upwards [sample43_complex, binom43_complex] with v hv hb
    have hq0 := Complex.slitPlane_ne_zero hv
    read_complex [CoverageReading.complex, FieldInterpretation.withHeadInterpretation,
      PowerExtension.complexWithHeads, hv, hb, hq0, complex_sqrt_eq_zero, intValue?_eq_some_iff]
  · intro E _
    refine quadraticQuotient43_cases
      (fun env => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env stationary)
      ?_ ?_ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ <;> intro env h <;>
        simpa only [CoverageReading.complex, ConditionHoldsWithPrincipalValues, HasValueOffCuts, stationary,
          evalWithPowers, Int.cast_zero, true_and] using h

end OSR.Rubi

module

public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.UndefinedWrittenResult
public import OSR.Toolkit.VariantCoverage
import OSR.Toolkit.InverseTangentSubstitution

@[expose] public section

/-! # Two charts for real quadratic powers with a common scale

Proportionality of the coefficients relative to their constant terms is
not proportionality of polynomials when both constant terms vanish. In
that case both quadratics contain `x`; factor its magnitude instead, keeping
the two remaining affine factors separate. In the other chart the source
powers ensure that the ratio of the constant terms is positive. -/

namespace OSR.Toolkit.QuadraticPowersWithCommonScale

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev mul := Expr.app2 .mul
abbrev absExpr := Expr.app1 .abs
abbrev x := v "x"
abbrev line (a b : String) := add (v a) (mul (v b) x)
abbrev quad (a b c : String) := add (line a b) (mul (v c) (.pow x (z 2)))
abbrev firstBase := quad "a" "b" "c"
abbrev secondBase := quad "d" "e" "f"
abbrev firstPower := Expr.pow firstBase (v "p")
abbrev secondPower := Expr.pow secondBase (v "q")
abbrev sumOrder := add (v "p") (v "q")
abbrev scaledResidual := Expr.pow secondBase sumOrder
abbrev scale := mul (v "a") (.pow (v "d") (z (-1)))
abbrev scaledCoefficient := Expr.pow scale (v "p")
abbrev scaledResult := mul scaledCoefficient (v "I1")
abbrev zeroResidual := mul (.pow (absExpr x) sumOrder)
  (mul (.pow (absExpr (line "b" "c")) (v "p")) (.pow (absExpr (line "e" "f")) (v "q")))
abbrev zeroResult := v "I1"

abbrev nonintegral : List Condition := [.nint (v "p"), .nint (v "q")]
abbrev proportional : List Condition :=
  [.eq (add (mul (v "c") (v "d")) (mul (mul (z (-1)) (v "a")) (v "f"))) (z 0),
   .eq (add (mul (v "b") (v "d")) (mul (mul (z (-1)) (v "a")) (v "e"))) (z 0)]
abbrev scaledConditions := proportional ++ nonintegral ++ [.ne (v "d") (z 0)]
abbrev zeroConditions := nonintegral ++ [.eq (v "a") (z 0), .eq (v "d") (z 0)]

/-- Pair the two source powers with their unchanged weight, which need not
    be a polynomial for the analytic argument. -/
def ReadsWeight (E : HeadInterpretation ℝ) (F W : Expr) : Prop :=
  ∀ env : String → ℝ, ∀ t : ℝ,
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let r := Function.update env "x" t
    TermIsDefined I P r F → TermIsDefined I P r W ∧
      TermIsDefined I P r firstPower ∧ TermIsDefined I P r secondPower ∧
      exprValue I P r F = exprValue I P r firstPower * exprValue I P r secondPower * exprValue I P r W

/-- Multiplicativity of positive powers applies to magnitudes after the
    common variable has been taken out of each base. -/
theorem factor_common_variable {t A B p q : ℝ} (hA : 0 < t*A) (hB : 0 < t*B) :
    (t*A)^p * (t*B)^q = |t|^(p+q) * (|A|^p * |B|^q) := by
  rw [← abs_of_pos hA, ← abs_of_pos hB, abs_mul, abs_mul,
    Real.mul_rpow (abs_nonneg t) (abs_nonneg A), Real.mul_rpow (abs_nonneg t) (abs_nonneg B),
    Real.rpow_add (abs_pos.mpr (left_ne_zero_of_mul hA.ne'))]
  ring

local macro "read_values" loc:Lean.Parser.Tactic.location : tactic =>
  `(tactic| simp [TermIsDefined, AllConditionsHold, AllIntegrandsDefined, ConditionHolds, exprValue,
    Expr.closed, assignmentWithIntegrals, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.real, PowerExtension.realWithHeads, Function.update] $loc)

/-- On the nonzero constant chart the literal split head is unnecessary. -/
theorem scaled_reduction (E : HeadInterpretation ℝ) {F W : Expr} (hW : ReadsWeight E F W) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" scaledConditions F scaledResult [("I1", mul scaledResidual W)] := by
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by change isLinearInIntegrals "x" ["I1"] scaledResult = true; decide) fun env hs t ht => ?_
  obtain ⟨hWd, hF, hG, hval⟩ := hW env t ht
  read_values at hs hF hG hval
  let Q := env "a" + env "b"*t + env "c"*t^2
  let R := env "d" + env "e"*t + env "f"*t^2
  obtain ⟨hc, hb, hp, hq, hd⟩ := hs
  have hQ : 0 < Q := hF.resolve_right (fun h => by obtain ⟨k,hk⟩ := h.2; exact hp k hk)
  have hR : 0 < R := hG.resolve_right (fun h => by obtain ⟨k,hk⟩ := h.2; exact hq k hk)
  have hEq : Q = (env "a" * (env "d")⁻¹) * R := by
    dsimp [Q,R]; field_simp
    linear_combination t * hb + t^2 * hc
  have hPos : 0 < env "a" * (env "d")⁻¹ := pos_of_mul_pos_left (hEq ▸ hQ) hR.le
  have hval' : Q ^ env "p" * R ^ env "q" = (env "a" * (env "d")⁻¹) ^ env "p" * R ^ (env "p" + env "q") := by
    rw [hEq, Real.mul_rpow hPos.le hR.le, mul_assoc, ← Real.rpow_add hR]
  refine ⟨⟨⟨?_, hWd⟩, trivial⟩, ?_, ?_⟩
  · read_values at ⊢
    exact .inl hR
  · read_values at ⊢
    exact ⟨hd, .inl hPos⟩
  · read_values at ⊢
    rw [hval]
    change _ * (R^(env "p"+env "q") * _) = Q^env "p" * R^env "q" * _
    rw [hval', mul_assoc]

/-- At zero constant terms, retain both affine factors and extract the
    common magnitude to the sum of the orders. -/
theorem zero_reduction (E : HeadInterpretation ℝ) {F W : Expr} (hW : ReadsWeight E F W) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" zeroConditions F zeroResult [("I1", mul zeroResidual W)] := by
  refine (InterpretationLaws.realWithHeads E).reductionHolds_of_linear_combination (by change isLinearInIntegrals "x" ["I1"] zeroResult = true; decide) fun env hs t ht => ?_
  obtain ⟨hWd, hF, hG, hval⟩ := hW env t ht
  read_values at hs hF hG hval
  obtain ⟨hnp, hnq, ha, hd⟩ := hs
  let A := env "b" + env "c"*t
  let B := env "e" + env "f"*t
  have hA : 0 < t*A := by
    rw [show t*A = env "a" + env "b"*t + env "c"*t^2 by simp [A,ha]; ring]
    exact hF.resolve_right (fun h => by obtain ⟨k,hk⟩ := h.2; exact hnp k hk)
  have hB : 0 < t*B := by
    rw [show t*B = env "d" + env "e"*t + env "f"*t^2 by simp [B,hd]; ring]
    exact hG.resolve_right (fun h => by obtain ⟨k,hk⟩ := h.2; exact hnq k hk)
  refine ⟨⟨⟨?_, hWd⟩, trivial⟩, trivial, ?_⟩
  · read_values at ⊢
    exact ⟨.inl (left_ne_zero_of_mul hA.ne'), .inl (right_ne_zero_of_mul hA.ne'),
      .inl (right_ne_zero_of_mul hB.ne')⟩
  · read_values at ⊢
    rw [hval, show env "a" + env "b"*t + env "c"*t^2 = t*A by simp [A,ha]; ring,
      show env "d" + env "e"*t + env "f"*t^2 = t*B by simp [B,hd]; ring, factor_common_variable hA hB]


/-- Written proportionality, the two nonintegral selectors, and a nonpositive
    quotient of the leading coefficients. The integer split is the open `k`
    used by the written catalogue statement. -/
abbrev writtenConditions := proportional ++ nonintegral ++
  [.or (.eq (v "f") (z 0)) (.ge (z 0) (mul (v "c") (.pow (v "f") (z (-1))))),
   .int (.fn "k" (.args [v "p"]))]

/-- The source can have other written selectors (such as `PolyQ`). -/
def atWrittenConditions (r : CalculusRule) (extra : List Condition := [])
    (legacyId : Option String := r.legacyId) : CalculusRule :=
  { r with
    id := r.id ++ "AsPrinted"
    conditions := writtenConditions ++ extra
    offCutReal := []
    legacyId := legacyId }

def byFactoringVariable (r : CalculusRule) (W : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "ByFactoringVariable"
    conditions := zeroConditions
    result := zeroResult
    integrals := [("I1", mul zeroResidual W)] }

def byMergingProportionalPowers (r : CalculusRule) (W : Expr) : CalculusRule :=
  { r with
    id := r.id ++ "ByMergingProportionalPowers"
    conditions := scaledConditions
    result := scaledResult
    integrals := [("I1", mul scaledResidual W)] }

/-- If `d = 0` and `a ≠ 0`, the coefficient equations would make the
    second powered base identically zero, contradicting source definedness. -/
theorem zero_second_constant_forces_zero_first (E : HeadInterpretation ℝ) {F W : Expr}
    (hW : ReadsWeight E F W) {env : String → ℝ} {t : ℝ}
    (hd : env "d" = 0)
    (hprop : AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env proportional)
    (ht : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) F) :
    env "a" = 0 := by
  have ht := ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht
  have hh := (hW env t ht).2.2.1
  read_values at hprop hh
  by_contra ha
  have hf : env "f" = 0 := by simpa [hd, ha] using hprop.1
  have he : env "e" = 0 := by simpa [hd, ha] using hprop.2
  simp [hd, he, hf] at hh

/-- The two cases cover the written source, including degrees one and zero. -/
theorem scale_cases_cover {r : CalculusRule} {extra : List Condition} {W : Expr}
    (hx : r.x = "x") (hc : r.excluded = [])
    (hr : ∀ E, ReadsWeight E r.body W) (E : HeadInterpretation ℝ) :
    (CoverageReading.real E).CoversAt (atWrittenConditions r extra)
      [byFactoringVariable (atWrittenConditions r extra) W, byMergingProportionalPowers (atWrittenConditions r extra) W] := by
  refine CoverageReading.coversAt_of_eq_or_ne (fun env => env "d") ?_ ?_
  · intro env t hs hd
    have hprop : AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env proportional := by
      let L := InterpretationLaws.realWithHeads E
      apply L.allConditionsHold_of_conditions
      intro c h
      exact hs.1 c (by simp only [atWrittenConditions, writtenConditions, List.mem_append]; exact Or.inl (Or.inl (Or.inl h)))
    have ha := zero_second_constant_forces_zero_first E (hr E) hd hprop (by simpa [atWrittenConditions, hx, CoverageReading.real] using hs.2.self_of_nhds)
    refine ⟨?_, ?_⟩
    · intro cond h
      simp only [byFactoringVariable, zeroConditions, nonintegral, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact hs.1 _ (by simp [atWrittenConditions])
      · exact hs.1 _ (by simp [atWrittenConditions])
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using ha
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd
    · simpa [byFactoringVariable, atWrittenConditions, CoverageReading.real, hc, undefinedAtZerosOf, undefinedOnBranchCutsOf] using hs.2
  · intro env t hs hd
    refine ⟨?_, ?_⟩
    · intro cond h
      simp only [byMergingProportionalPowers, scaledConditions, proportional, nonintegral,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact hs.1 _ (by simp [atWrittenConditions])
      · exact hs.1 _ (by simp [atWrittenConditions])
      · exact hs.1 _ (by simp [atWrittenConditions])
      · exact hs.1 _ (by simp [atWrittenConditions])
      · simpa [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using hd
    · simpa [byMergingProportionalPowers, atWrittenConditions, CoverageReading.real, hc, undefinedAtZerosOf, undefinedOnBranchCutsOf] using hs.2


/-- At the witness, the two bases are `x` and `x+x²`. The split order `-1`
    is the integer part of the chosen `p = -3/2`; all other open functions
    (in particular a polynomial weight) may be taken to be constant one. -/
noncomputable def scaleWitness : String → ℝ := fun s =>
  if s = "a" ∨ s = "c" ∨ s = "d" then 0 else if s = "p" then -3/2 else if s = "q" then 1/2 else 1

def witnessInterpretation (E : HeadInterpretation ℝ) : HeadInterpretation ℝ :=
  { E with fn := fun s _ => if s = "k" then -1 else 1, fnDefined := fun _ _ => True }

private theorem half_not_integer (n : ℤ) : (1/2 : ℝ) ≠ n := by
  intro h
  have h' : (1 : ℝ) = ((2*n : ℤ) : ℝ) := by push_cast; linear_combination 2*h
  have : (1 : ℤ) = 2*n := by exact_mod_cast h'
  omega

private theorem negative_three_halves_not_integer (n : ℤ) : (-(3/2) : ℝ) ≠ n := by
  intro h
  have h' : (1/2 : ℝ) = ((n+2 : ℤ) : ℝ) := by push_cast; linear_combination h
  exact half_not_integer _ h'

/-- The source tests hold at the regular witness with the leading coefficient
    quotient zero. -/
theorem scale_witness_satisfies (E : HeadInterpretation ℝ) :
    ∀ cond ∈ writtenConditions, (CoverageReading.real (witnessInterpretation E)).condition scaleWitness cond := by
  intro cond h
  simp only [writtenConditions, proportional, nonintegral, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [CoverageReading.real, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      DefinedArgumentsWithPowers, evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.real, PowerExtension.realWithHeads, Expr.closed, scaleWitness, witnessInterpretation, intValue?_eq_some_iff,
      negative_three_halves_not_integer, half_not_integer]

abbrev integerPart := Expr.fn "k" (.args [v "p"])
abbrev fractionalPart := add (v "p") (mul (z (-1)) integerPart)
abbrev writtenResult := mul (mul (mul (.pow (v "a") integerPart) (.pow firstBase fractionalPart))
  (.pow (mul (.pow (v "d") integerPart) (.pow secondBase fractionalPart)) (z (-1)))) (v "I1")

/-- No assignment to the residual primitive gives a value to the written
    prefactor, because the term `a^k` already has a pole. -/
theorem scale_witness_result_undefined (E : HeadInterpretation ℝ) (Φ : String → ℝ → ℝ) :
    ¬ (CoverageReading.real (witnessInterpretation E)).defined default (assignmentWithIntegralValues scaleWitness ["I1"] Φ "x" 1) writtenResult := by
  norm_num [CoverageReading.real, DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers,
    evalArgumentsWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
    PowerExtension.realWithHeads, PowerExtension.real, Expr.closed, assignmentWithIntegralValues,
    scaleWitness, witnessInterpretation, Function.update]

end OSR.Toolkit.QuadraticPowersWithCommonScale

module

public import OSR.Toolkit.RealPowers
import OSR.Toolkit.RealPowerValues
public import OSR.Toolkit.WeightedIntegral
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.LawsWithHeads
public import OSR.Heads.Comparison

@[expose] public section
noncomputable section

/-! # Sign of the written doubled power in a square-factor rewrite

The identity for `(s² / c)^p` produces a power of the signed factor `s`, not
`|s|`. The sign must therefore be checked when the outer order is not integral.
-/

namespace OSR.Toolkit
open OSR OSR.Calculus OSR.FractionalPower

/-- The printed two powers and their equality, over the domain of the source. -/
theorem real_written_square_factor_iff {c s p : ℝ} (h : PowerExtension.real.powDefined (s ^ 2 / c) p) :
    (PowerExtension.real.powDefined c p ∧ PowerExtension.real.powDefined s (2 * p) ∧
      (s ^ 2 / c) ^ p = s ^ (2 * p) / c ^ p) ↔ (∃ j : ℤ, p = j) ∨ 0 < s := by
  have hsrc := base_ne_zero_of_pow_defined h
  have hs := fun h₀ : s = 0 => hsrc (by simp [h₀])
  have hc := fun h₀ : c = 0 => hsrc (by simp [h₀])
  by_cases hi : ∃ j : ℤ, p = j
  · obtain ⟨j, rfl⟩ := hi
    refine iff_of_true ⟨.inr ⟨hc, j, rfl⟩, ?_, ?_⟩ (.inl ⟨j, rfl⟩)
    · exact .inr ⟨hs, 2 * j, by push_cast; ring⟩
    · rw [show (2 : ℝ) * j = ((2 * j : ℤ) : ℝ) by push_cast; ring]
      simp only [Real.rpow_intCast, div_zpow, zpow_mul, zpow_ofNat]
  have hpos : 0 < s ^ 2 / c := h.elim id (fun ht => (hi ht.2).elim)
  have hcpos : 0 < c := (div_pos_iff.1 hpos).elim And.right (fun h => (not_lt_of_ge (sq_nonneg s) h.1).elim)
  constructor
  · rintro ⟨_, hout, heq⟩
    right
    by_contra! hn
    have hsneg := lt_of_le_of_ne hn hs
    obtain ⟨j, hj⟩ := hout.elim (fun hp => (not_lt_of_ge hn hp).elim) And.right
    rcases Int.even_or_odd j with ⟨k, hk⟩ | ho
    · apply hi ⟨k, ?_⟩
      rw [hk] at hj
      push_cast at hj
      linarith
    · have hneg : s ^ (2 * p) < 0 := by
        have eq : s = -(-s) := by simp
        rw [hj, Real.rpow_intCast, eq, ho.neg_zpow]
        exact neg_lt_zero.2 (zpow_pos (neg_pos.2 hsneg) _)
      exact (not_lt_of_ge (Real.rpow_nonneg hpos.le _))
        (heq ▸ div_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hcpos _))
  · rintro (hbad | hsp)
    · exact (hi hbad).elim
    · refine ⟨.inl hcpos, .inl hsp, ?_⟩
      rw [Real.div_rpow (sq_nonneg _) hcpos.le, ← Real.rpow_natCast_mul hsp.le]
      simp

/-- The version with signed factor `2s` and printed coefficient `1/(4^p c^p)`. -/
theorem real_written_doubled_square_factor {c s p : ℝ}
    (h : PowerExtension.real.powDefined (s ^ 2 / c) p) (hp : (∃ j : ℤ, p = j) ∨ 0 < s) :
    PowerExtension.real.powDefined c p ∧ PowerExtension.real.powDefined (2 * s) (2 * p) ∧
    (s ^ 2 / c) ^ p = (2 * s) ^ (2 * p) / ((4 : ℝ) ^ p * c ^ p) := by
  obtain ⟨hc, hsp, hpow⟩ := (real_written_square_factor_iff h).2 hp
  have hn : s ≠ 0 := fun e => base_ne_zero_of_pow_defined h (by simp [e])
  refine ⟨hc, ?_, ?_⟩
  · rcases hp with ⟨j, rfl⟩ | hs
    · exact .inr ⟨mul_ne_zero two_ne_zero hn, 2*j, by push_cast; ring⟩
    · exact .inl (mul_pos two_pos hs)
  · have hmul : (2 * s) ^ (2 * p) = (2 : ℝ) ^ (2 * p) * s ^ (2 * p) := by
      rcases hp with ⟨j, rfl⟩ | hs
      · rw [show (2 : ℝ) * j = ((2*j : ℤ) : ℝ) by push_cast; ring]
        simp only [Real.rpow_intCast, mul_zpow]
      · exact Real.mul_rpow (by norm_num) hs.le
    have h4 : (2 : ℝ) ^ (2 * p) = (4 : ℝ) ^ p := by
      have H := Real.rpow_natCast_mul (show (0 : ℝ) ≤ 2 by norm_num) 2 p
      norm_num at H
      exact H
    rw [hmul, hpow, h4]
    have hn4 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) p).ne'
    field_simp

/-- Require an integral `p` or a positive signed factor wherever the source has a value. -/
def writtenSquareFactorCondition (s F : Expr) : Condition :=
  .or (.int (.var "p")) (.pred Heads.differByPositiveReal.sym "x"
    (.args [.app2 .add s (.app2 .mul (.int 0) F), .int 0]) (.args []))

/-- Read the exact condition at a point of the written source. -/
theorem writtenSquareFactorCondition_at {E : HeadInterpretation ℝ}
    (hA : E.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    {s F : Expr} {env : String → ℝ} {x : ℝ}
    (h : ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env (writtenSquareFactorCondition s F))
    (hs : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" x) s)
    (hF : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" x) F) :
    (∃ j : ℤ, env "p" = j) ∨ 0 < evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) (Function.update env "x" x) s := by
  rcases h with h | ⟨-, -, h⟩
  · left
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.toInt?_eq] using h
  · right
    obtain ⟨r, hr, he⟩ := (hA _ _).1 h x ⟨hs, trivial, hF⟩ trivial
    have he' : evalWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E) (Function.update env "x" x) s = r := by
      simpa [evalWithPowers] using he
    rwa [he']

/-! ### The literal two encodings of the square reduction -/

def writtenSquareSource (W : Expr) : Expr :=
  .app2 .mul W (.pow (.app2 .add (.app2 .add (.var "a")
    (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.var "p"))

def writtenSquareHalfFactor : Expr :=
  .app2 .add (.app2 .mul (.var "b") (.pow (.int 2) (.int (-1))))
    (.app2 .mul (.var "c") (.pow (.var "x") (.var "n")))

def writtenSquareFactor (doubled : Bool) : Expr :=
  if doubled then .app2 .add (.var "b") (.app2 .mul (.app2 .mul (.int 2) (.var "c"))
    (.pow (.var "x") (.var "n"))) else writtenSquareHalfFactor

def writtenSquareConditions (W : Expr) : List Condition :=
  [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
   .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4))
    (.var "a")) (.var "c"))) (.int 0),
   .ne (.var "c") (.int 0), writtenSquareFactorCondition writtenSquareHalfFactor (writtenSquareSource W)]

def writtenSquarePrefactor (doubled : Bool) : Expr :=
  let cp := Expr.pow (.var "c") (.var "p")
  .app2 .mul (.int 1) (.pow (if doubled then .app2 .mul (.pow (.int 4) (.var "p")) cp else cp) (.int (-1)))

def writtenSquareResidual (doubled : Bool) (W : Expr) : Expr :=
  .app2 .mul W (.pow (writtenSquareFactor doubled) (.app2 .mul (.int 2) (.var "p")))

/-- Both forms differ only by writing twice the factor and inserting `4^p` in the divisor. -/
theorem real_written_square_reduction (E : HeadInterpretation ℝ)
    (hA : E.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning)
    (doubled : Bool) (W : Expr) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      "x" (writtenSquareConditions W) (writtenSquareSource W)
      (.app2 .mul (writtenSquarePrefactor doubled) (.var "I1")) [("I1", writtenSquareResidual doubled W)] := by
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide)
    (by cases doubled <;> decide) fun env hcs x hF => ?_
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  let L := InterpretationLaws.realWithHeads E
  have hh := hF.2.1.1.2.2
  have hv : DefinedWithPowers I P (Function.update env "x" x) writtenSquareHalfFactor := by
    refine ⟨⟨trivial, ?_⟩, ⟨trivial, hh⟩⟩
    simp [DefinedWithPowers, evalWithPowers, I, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      intValue_real_neg_one]
  have hchart := writtenSquareFactorCondition_at hA (hcs _ (by simp [writtenSquareConditions])) hv hF
  simp [writtenSquareHalfFactor, evalWithPowers, L.pow.pow_neg_one, I, P,
    FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] at hchart
  have hn : env "n2" = 2 * env "n" := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hcs (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [writtenSquareConditions])
  have hd : (env "b") ^ 2 + -1 * 4 * env "a" * env "c" = 0 := by
    have h := hcs _ (by simp [writtenSquareConditions] :
      .eq (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4))
        (.var "a")) (.var "c"))) (.int 0) ∈ writtenSquareConditions W)
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, L.pow.pow_two, I,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, intValue_real_two] using h
  have hc : env "c" ≠ 0 := by
    simpa [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] using
      hcs (.ne (.var "c") (.int 0)) (by simp [writtenSquareConditions])
  have hs : RealPowerIsDefined x (env "n") := by
    simpa [DefinedWithPowers, evalWithPowers, Expr.closed, pow_defined_iff_real] using hh
  have h2 : x ^ (env "n2") = (x ^ (env "n")) ^ (2 : ℕ) := by
    have h := (L.alg.mul_int x (env "n") 2 hs).2
    rw [hn]
    simpa [realWithHeads_pow, mul_comm] using h
  let s : ℝ := env "b" * 2⁻¹ + env "c" * x ^ env "n"
  have he : env "a" + env "b" * x ^ env "n" + env "c" * x ^ env "n2" = s ^ 2 / env "c" := by
    rw [h2]
    dsimp [s]
    apply (eq_div_iff hc).2
    ring_nf at hd ⊢
    linarith
  have hpow : RealPowerIsDefined (s ^ 2 / env "c") (env "p") := by
    rw [← he]
    simpa [writtenSquareSource, DefinedWithPowers, evalWithPowers, Expr.closed, realWithHeads_pow, pow_defined_iff_real] using hF.2.2.2
  have hW := hF.1
  cases doubled
  · obtain ⟨hC, hS, H⟩ := (real_written_square_factor_iff hpow).2 hchart
    change RealPowerIsDefined (env "c") (env "p") at hC
    change RealPowerIsDefined s (2 * env "p") at hS
    have hC0 := hC.pow_ne
    simp [writtenSquarePrefactor, writtenSquareResidual, writtenSquareFactor, writtenSquareHalfFactor,
      writtenSquareSource, DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, Expr.closed,
      realWithHeads_pow, pow_defined_iff_real, hW, hs, hC, hC0, hS, show env "b" * 2⁻¹ + env "c" * x ^ env "n" = s from rfl, he]
    exact ⟨by rw [H, div_eq_mul_inv]; ring, hasDerivAt_const _ _⟩
  · obtain ⟨hC, hS, H⟩ := real_written_doubled_square_factor hpow hchart
    change RealPowerIsDefined (env "c") (env "p") at hC
    change RealPowerIsDefined (2 * s) (2 * env "p") at hS
    have h4 : RealPowerIsDefined 4 (env "p") := .inl (by norm_num)
    have hC0 := hC.pow_ne
    have h40 := h4.pow_ne
    have hS' : env "b" + 2 * env "c" * x ^ env "n" = 2 * s := by dsimp [s]; ring
    simp [writtenSquarePrefactor, writtenSquareResidual, writtenSquareFactor, writtenSquareSource,
      DefinedWithPowers, evalWithPowers, L.pow.pow_neg_one, Expr.closed, realWithHeads_pow, pow_defined_iff_real,
      hW, hs, hC, hC0, h4, h40, hS', hS, he]
    exact ⟨by rw [H, div_eq_mul_inv]; ring, hasDerivAt_const _ _⟩

end OSR.Toolkit

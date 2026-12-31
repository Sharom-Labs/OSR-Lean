module

public import OSR.Rubi.Chapter01.Section01_01_02_09.StatedLocallyConstantFactor
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.PositiveFactor

@[expose] public section
noncomputable section

/-! # Merging two proportional affine powers on either real chart -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample OSR.Toolkit Filter Topology

namespace ProportionalAffineCharts
abbrev v := Expr.var
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev inv (e : Expr) := Expr.pow e (.int (-1))
abbrev firstAffine := add (v "d") (mul (v "e") (v "x"))
abbrev secondAffine := add (v "f") (mul (v "g") (v "x"))
abbrev weight := Expr.pow (add (v "a") (mul (v "c") (.pow (v "x") (.int 2)))) (v "p")
abbrev nz (s : String) := Condition.ne (v s) (.int 0)
abbrev proportional : Condition := .eq (add (mul (v "e") (v "f")) (mul (mul (.int (-1)) (v "d")) (v "g"))) (.int 0)
abbrev written : List Condition := [proportional]

private def env : String → ℝ := fun k => if k = "f" ∨ k = "g" then -1 else if k = "m" then 1/2 else 1

private theorem sample_source : ∀ᶠ x in 𝓝 (1 : ℝ), 0 < 1+x ∧ -1 + -1*x < 0 ∧ 0 < 1+x^2 := by
  filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with x hx
  have hx' : 0 < x := hx
  exact ⟨by linarith, by linarith, by positivity⟩

private theorem not_integer_three_halves : ¬ ∃ j : ℤ, (3/2 : ℝ) = j := by
  rintro ⟨j, hj⟩
  have h1 : (1 : ℤ) < j := by exact_mod_cast (show (1 : ℝ) < (j : ℝ) by rw [← hj]; norm_num)
  have h2 : j < (2 : ℤ) := by exact_mod_cast (show (j : ℝ) < (2 : ℝ) by rw [← hj]; norm_num)
  omega

/-- At a regular source point the destination in the printed rule is
available exactly when `m` is integral or the scale is positive. -/
theorem written_destination_iff {s u m n : ℝ} (hA : PowerExtension.real.powDefined (s*u) m)
    (hB : PowerExtension.real.powDefined u n) :
    PowerExtension.real.powDefined u (m+n) ↔ (∃ j : ℤ, m = j) ∨ 0 < s := by
  constructor
  · intro h
    by_cases hp : 0 < u
    · rw [real_powDefined_iff] at hA
      exact hA.elim (fun hs => Or.inr ((mul_pos_iff_of_pos_right hp).mp hs)) (fun hs => Or.inl hs.2)
    · rw [real_powDefined_iff] at h hB
      obtain ⟨_, j, hj⟩ := h.resolve_left hp
      obtain ⟨_, k, hk⟩ := hB.resolve_left hp
      refine Or.inl ⟨j-k, ?_⟩
      push_cast
      linarith
  · intro hc
    have hd := (PositiveFactor.realWithHeads .none).pow_mul_of_int_or_pos
      PowerDerivativeLaws.real (InterpretationLaws.realWithHeads .none).alg hc hA
    exact ((InterpretationLaws.realWithHeads .none).alg.add u m n hd.1 hB).1

/-- The complementary decomposition is always available when the printed
one is not, provided the source actually has a value. -/
theorem either_anchor {s u m n : ℝ} (hA : PowerExtension.real.powDefined (s*u) m)
    (hB : PowerExtension.real.powDefined u n) :
    ((∃ j : ℤ, m = j) ∨ 0 < s) ∨ (∃ j : ℤ, n = j) := by
  rw [real_powDefined_iff] at hA hB
  rcases hA with ha | ⟨_, hm⟩
  · rcases hB with hb | ⟨_, hn⟩
    · exact Or.inl (Or.inr ((mul_pos_iff_of_pos_right hb).mp ha))
    · exact Or.inr hn
  · exact Or.inl (Or.inl hm)

end ProportionalAffineCharts

open ProportionalAffineCharts OSR.Toolkit.BinomialOrderSplitting

def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted : CalculusRule :=
  {rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting with id := rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting.id ++ "AsPrinted", offCutComplex := [], conditions := written }

noncomputable def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.heads : List HeadSemantics := []


/-- `firstAffine=2` but `secondAffine=-2` at the witness. The source order on `secondAffine` is `1`;
the written destination instead raises `secondAffine` to `3/2`. -/
theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted_not_holds_real :
    ¬ rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.heads .real := by
  intro h
  let E : HeadInterpretation ℝ := .none
  have hn := not_integer_three_halves
  refine not_holdsOnDomain_of_reduction_residual_undefined (r := rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted) rfl env 1 ?_ ?_
    rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.integrals.head! (by simp [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, List.head!]) ?_ (h.2 E (by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.heads]))
  · real_defined [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, written, proportional, nz, v, add, mul, env, E, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads]
  · filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, E, Function.update, hx.1, hx.2.1.ne, hx.2.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    exact Or.inr ⟨by linarith [hx.2.1], 1, by norm_num⟩
  · real_defined [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, E, List.head!, Function.update, hn,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]

/-- Split the first affine order without merging powers on oppositely signed bases. -/
def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting : CalculusRule :=
  splitOrder rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted
    (.left (.left .factor (.pow secondAffine (.var "n"))) weight) "d" "e" (.var "x") (.var "m")

def rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting_holds_real :
    rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The split does not need a sign test or an order test on the written source. -/
theorem rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.heads [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrintedByBinomialOrderSplitting] .real := by
  let E : HeadInterpretation ℝ := .none
  refine ⟨by simp, ?_, ⟨E, env, 1, by simp [HeadInterpretation.Admits, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted.heads], ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, written, proportional, nz, v, add, mul, env, E,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
  · simp only [CoverageReading.real]
    filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAsPrinted, rubi01_01_02_09Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, env, E, Function.update, hx.1, hx.2.1.ne, hx.2.2,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads]
    exact Or.inr ⟨by linarith [hx.2.1], 1, by norm_num⟩
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi

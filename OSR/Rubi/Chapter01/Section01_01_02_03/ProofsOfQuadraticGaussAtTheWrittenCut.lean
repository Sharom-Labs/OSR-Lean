module

public import OSR.Rubi.Chapter01.Section01_01_02_03.StatedRules014To015
public import OSR.Toolkit.VariantCoverage
public import OSR.Toolkit.WeightedDegreeReductions
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.RealRule

@[expose] public section
noncomputable section

/-!
# Gauss arguments in the balanced quadratic pair

Both written formulae share the Gauss argument. The refutation uses the
original orders `p=-1`, `q=-1/2`, at a point where the first source base is
negative but its integer power is defined and the second base is positive.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.FractionalPower.RealCounterexample
open OSR.Toolkit OSR.Toolkit.BinomialOrderSplitting Filter Topology


private def sample : String → ℝ := fun s =>
  if s = "a" then 2 else if s = "b" then -3 else if s = "p" then -1 else if s = "q" then -(1/2) else 1

private theorem not_nonpositive_integer_of_positive {x : ℝ} (hx : 0 < x) : ¬ IsNonpositiveInteger x := by
  rintro ⟨n, rfl⟩
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem real_neg_one_integral : ∃ k : ℤ, (-1 : ℝ) = k := ⟨-1, by norm_num⟩

/-- The upper parameter `1/2` matches `3/2 = 1/2 + 1`, and is not a pole.
The other upper parameter may terminate the series. This is a statement
about the registered head, not about alternative continuations. -/
theorem balanced_quadratic_gauss_head_domain (p z : ℝ) :
    Hypergeometric2F1Domain (· < 1) (1/2) (-p) (3/2) z ↔
      z < 1 ∨ IsNonpositiveInteger (-p) := by
  have half : ¬ IsNonpositiveInteger (1/2 : ℝ) := not_nonpositive_integer_of_positive (by norm_num)
  constructor
  · rintro (⟨_, _, hz | h⟩ | ⟨_, _, hz⟩)
    · exact Or.inl hz
    · exact False.elim (half h)
    · exact hz
  · exact fun hz => Or.inr ⟨by norm_num, half, hz⟩

private theorem sample_head_undefined (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real [Heads.hypergeometric2F1]) :
    ¬ E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ ([1/2, 1, 3/2, 5/4] : List ℝ) := by
  have hm := hE Heads.hypergeometric2F1 (by simp) _ rfl
  simp only [HeadInterpretation.GivesMeaning, Heads.hypergeometric2F1] at hm
  intro h
  have hc : Hypergeometric2F1Domain (· < 1) (1/2) (-(-1 : ℝ)) (3/2) (5/4) := by
    simpa only [neg_neg] using (hm _).2.1 h
  rw [balanced_quadratic_gauss_head_domain] at hc
  rcases hc with hcut | hpoly
  · norm_num at hcut
  · exact (not_nonpositive_integer_of_positive (show 0 < -(-1 : ℝ) by norm_num)) hpoly

private theorem sample_source : ∀ᶠ x : ℝ in 𝓝 1, 2 + -(3 * x ^ 2) ≠ 0 ∧ 0 < 1 + x ^ 2 := by
  have ha : ∀ᶠ x : ℝ in 𝓝 1, 2 + -3 * x ^ 2 < 0 :=
    (show ContinuousAt (fun x : ℝ => 2 + -3 * x ^ 2) 1 by fun_prop).eventually (gt_mem_nhds (by norm_num))
  exact ha.mono fun x hx => ⟨by convert hx.ne using 1 <;> ring, by positivity⟩

/-- The literal Gauss result on the release tests, including optional coefficients. -/
def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.conditions.take 4
    offCutComplex := [] }

noncomputable def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads

/-- The literal Gauss result on the release tests, including optional coefficients. -/
def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors : CalculusRule :=
  { rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm with
    id := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.id ++ "OnWrittenSelectors"
    conditions := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.conditions.take 2
    offCutComplex := [] }

noncomputable def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads : List HeadSemantics := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads

/-- The printed nonterminating Gauss head is at `5/4`, not on its real chart. -/
theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hb := sample_head_undefined E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors) rfl sample 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, hx.1, hx.2, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · real_defined [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, hb, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]

/-- The version with movable orders has the same failure at the same sample. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_not_holds_real :
    ¬ rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hb := sample_head_undefined E hE
  refine not_holdsOnDomain_of_closed_form_undefined (r := rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors) rfl sample 1 ?_ ?_ ?_ (h.2 E hE)
  · real_defined [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, hx.1, hx.2, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · real_defined [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, hb, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]

/-- Coefficient/degree splitting keeps the original selectors and does not
require evaluating the Gauss function. It is a reduction, not a primitive. -/
def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder { rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors with shape := .antiderivRec }
    (.left .factor (.pow (binomial "c" "d" (.pow (.var "x") (.int 2))) (.var "q")))
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting : CalculusRule :=
  splitOrder { rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors with shape := .antiderivRec }
    (.left .factor (.pow (binomial "c" "d" (.pow (.var "x") (.int 2))) (.var "q")))
    "a" "b" (.pow (.var "x") (.int 2)) (.var "p")

def rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

def rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads : List HeadSemantics := []

theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting_holds_real :
    rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.HoldsForAllExponentsWithHeads rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting.heads .real :=
  splitOrder_holds_real ⟨rfl, rfl⟩ rfl rfl rfl rfl (by decide)

/-- The algebraic complement of the Gauss argument. Here `u = x²` and
`k = b/a`. This does not assume either intercept is positive. -/
theorem balanced_quadratic_gauss_signed_complement {c d k u : ℝ} (h : 0 < c + d * u) :
    -(k*c-d)*u/(c+d*u) < 1 ↔ 0 < c * (1+k*u) := by
  rw [div_lt_iff₀ h, one_mul]
  constructor <;> intro h' <;> nlinarith only [h']

private theorem exists_right_with_affine_positive {t a b : ℝ} (h : 0 < a + b * t) :
    ∃ x, t < x ∧ 0 < a + b * x := by
  let δ := (a + b * t) / (2 * (|b| + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hbδ : |b| * δ < a + b * t := by
    dsimp only [δ]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (abs_nonneg b) h.le, h]
  have hbound := mul_le_mul_of_nonneg_right (neg_abs_le b) hδ.le
  exact ⟨t + δ, by linarith, by rw [mul_add]; linarith⟩

/-- Exact parameter-space coverage of the nonterminating head for Rule 14.
The quantified source chart is `u=x²≥0`, `1+k*u≠0` (an integral first
order), and `c+d*u>0` (a nonintegral second order). The last disjunct is
an empty source, not a real analytic continuation. -/
theorem balanced_quadratic_gauss_nonterminating_covers_source_iff {c d k : ℝ} (hc : c ≠ 0) :
    (∀ u : ℝ, 0 ≤ u → 1 + k*u ≠ 0 → 0 < c + d*u → -(k*c-d)*u/(c+d*u) < 1) ↔
      0 ≤ k*c-d ∨ (0 < c ∧ 0 ≤ k) ∨ (c < 0 ∧ d ≤ 0) := by
  constructor
  · intro H
    by_cases hΔ0 : 0 ≤ k*c-d
    · exact Or.inl hΔ0
    have hΔ : k*c-d < 0 := lt_of_not_ge hΔ0
    rcases lt_or_gt_of_ne hc with hneg | hpos
    · by_cases hd0 : d ≤ 0
      · exact Or.inr (Or.inr ⟨hneg, hd0⟩)
      exfalso
      have hd : 0 < d := lt_of_not_ge hd0
      let u₀ := -c/d
      have hu₀ : 0 < u₀ := by exact div_pos (neg_pos.mpr hneg) hd
      have hC₀ : c + d*u₀ = 0 := by dsimp [u₀]; field_simp [hd.ne'] <;> ring
      have hA₀ : 0 < 1 + k*u₀ := by
        dsimp [u₀]; rw [show 1+k*(-c/d) = (d-k*c)/d by field_simp <;> ring]
        exact div_pos (sub_pos.mpr (sub_neg.mp hΔ)) hd
      obtain ⟨u, hu, hA⟩ := exists_right_with_affine_positive hA₀
      have hC : 0 < c + d*u := by linarith [mul_pos hd (sub_pos.mpr hu)]
      have hbad := (balanced_quadratic_gauss_signed_complement hC).mp (H u (hu₀.trans hu).le hA.ne' hC)
      exact (not_lt_of_ge (mul_neg_of_neg_of_pos hneg hA).le) hbad
    · by_cases hk0 : 0 ≤ k
      · exact Or.inr (Or.inl ⟨hpos, hk0⟩)
      exfalso
      have hk : k < 0 := lt_of_not_ge hk0
      let u₀ := -1/k
      have hu₀ : 0 < u₀ := by dsimp [u₀]; exact div_pos_of_neg_of_neg (by norm_num) hk
      have hA₀ : 1 + k*u₀ = 0 := by
        dsimp [u₀]
        rw [show k * (-1 / k) = -1 by calc
          k * (-1 / k) = -(k * k⁻¹) := by ring
          _ = -1 := by rw [mul_inv_cancel₀ hk.ne]]
        norm_num
      have hC₀ : 0 < c + d*u₀ := by
        dsimp [u₀]; rw [show c+d*(-1/k) = (k*c-d)/k by field_simp [hk.ne] <;> ring]
        exact div_pos_of_neg_of_neg hΔ hk
      obtain ⟨u, hu, hC⟩ := exists_right_with_affine_positive hC₀
      have hA : 1+k*u < 0 := by linarith [mul_neg_of_neg_of_pos hk (sub_pos.mpr hu)]
      have hbad := (balanced_quadratic_gauss_signed_complement hC).mp (H u (hu₀.trans hu).le hA.ne hC)
      exact (not_lt_of_ge (mul_neg_of_pos_of_neg hpos hA).le) hbad
  · intro H u hu _ hC
    rcases H with hΔ | ⟨hc, hk⟩ | ⟨hc, hd⟩
    · exact (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hΔ) hu)
        hC.le).trans_lt zero_lt_one
    · apply (balanced_quadratic_gauss_signed_complement hC).mpr
      exact mul_pos hc (by linarith [mul_nonneg hk hu])
    · exfalso
      linarith [mul_nonpos_of_nonpos_of_nonneg hd hu]

/-- A defined variable real power cannot have a zero base. -/
private theorem variable_real_power_ne_zero {u e : ℝ} (h : PowerExtension.real.powDefined u e) : u ≠ 0 :=
  ((real_powDefined_iff _ _).1 h).elim (fun hp => hp.ne') And.left

/-- Over a defined source point for Rule 15, the head test is also exact
for availability of the prefactor. `r` is the Gauss complement, and `C`
is the second quadratic base. This does not assert a derivative on a new
parameter chart. -/
theorem balanced_quadratic_gauss_prefactor_and_head_domain
    {C q p r c : ℝ} (hC : PowerExtension.real.powDefined C q)
    (hbalance : p + q = -(3 / 2)) (hr : r ≠ 0) (hc : c ≠ 0) :
    (PowerExtension.real.powDefined r p ∧ PowerExtension.real.powDefined C (p + 1/2) ∧
      c * r ^ p * C ^ (p + 1/2) ≠ 0 ∧
      Hypergeometric2F1Domain (· < 1) (1/2) (-p) (3/2) (1-r)) ↔
    0 < r ∨ IsNonpositiveInteger (-p) := by
  have hhead : Hypergeometric2F1Domain (· < 1) (1/2) (-p) (3/2) (1-r) ↔
      0 < r ∨ IsNonpositiveInteger (-p) := by
    rw [balanced_quadratic_gauss_head_domain]
    exact or_congr (by constructor <;> intro h <;> linarith) Iff.rfl
  constructor
  · exact fun h => hhead.mp h.2.2.2
  · intro h
    have hCr : (∃ k : ℤ, p + 1/2 = k) ∨ 0 < C := by
      rcases (real_powDefined_iff _ _).mp hC with hp | ⟨_, k, hk⟩
      · exact Or.inr hp
      · exact Or.inl ⟨-k-1, by push_cast; linarith⟩
    have hrr : (∃ k : ℤ, p = k) ∨ 0 < r := by
      rcases h with hp | ⟨m, hm⟩
      · exact Or.inr hp
      · exact Or.inl ⟨m, by exact neg_injective (by simpa using hm)⟩
    have hnC := variable_real_power_ne_zero hC
    refine ⟨(real_powDefined_iff _ _).2 (hrr.elim (fun hi => Or.inr ⟨hr, hi⟩) Or.inl),
      (real_powDefined_iff _ _).2 (hCr.elim (fun hi => Or.inr ⟨hnC, hi⟩) Or.inl),
      mul_ne_zero (mul_ne_zero hc (RealRule.rpow_ne_zero hrr hr)) (RealRule.rpow_ne_zero hCr hnC),
      hhead.mpr h⟩

/-- The weighted order split covers the same source without calling Gauss. -/
theorem rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  refine ⟨by simp, ?_, ⟨E, sample, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · simp only [CoverageReading.real]
    filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule014TwoQuadraticBinomialPowersClosedForm, hx.1, hx.2, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

/-- The weighted order split covers the same source without calling Gauss. -/
theorem rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors_covered_by_variants_real :
    CalculusRule.CoveredByVariants rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors.heads [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectorsByBinomialOrderSplitting] .real := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _
    (show AllHeadsHaveMeaning HeadSemantics.real rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm.heads from hypergeometric2F1_allHeadsHaveMeaning_real)
  refine ⟨by simp, ?_, ⟨E, sample, 1, hE, ?_, ?_⟩, ?_⟩
  · intro w hw
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨rfl, rfl, rfl⟩
  · simp only [CoverageReading.real]
    real_defined [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · simp only [CoverageReading.real]
    filter_upwards [sample_source] with x hx
    real_defined [rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedFormOnWrittenSelectors, rubi01_01_02_03Rule015TwoQuadraticBinomialPowersClosedForm, hx.1, hx.2, sample, real_neg_one_integral, intValue?_eq_some_iff,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, FieldInterpretation.real,
      Function.update, evalArgumentsWithPowers, DefinedArgumentsWithPowers, Real.rpow_zero]
  · intro E _ env t h
    exact ⟨_, List.mem_singleton_self _, h.1, h.2⟩

end OSR.Rubi

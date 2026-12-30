module

public import OSR.Rubi.Chapter03.Section03_05.ProofsAtRepeatedEulerRoots
import OSR.Toolkit.EulerShiftCovers

@[expose] public noncomputable section

/-! # Splitting a primitive across a real repeated square root -/
namespace OSR.Toolkit
open Filter Topology

/-- A primitive on either side of a fold contributes on its own half-line.
At the fold the sum is differentiable when the two derivatives agree there. -/
theorem hasDerivAt_sum_clipped {L R : ℝ → ℝ} {l r a x : ℝ}
    (hl : HasDerivAt L l (min x a)) (hr : HasDerivAt R r (max x a))
    (he : x = a → l = r) :
    HasDerivAt (fun y => L (min y a) + R (max y a)) (if x ≤ a then l else r) x := by
  rcases lt_trichotomy x a with hx | rfl | hx
  · rw [min_eq_left hx.le] at hl
    rw [ite_eq_left hx.le]
    apply (hl.add_const (R a)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    change y < a at hy
    simp [min_eq_left hy.le, max_eq_right hy.le]
  · simp only [min_self, max_self] at hl hr
    rw [ite_eq_left le_rfl]
    have hR := hr.congr_deriv (he rfl).symm
    have h₁ : HasDerivWithinAt (fun y => L (min y x) + R (max y x)) l (Set.Iic x) x :=
      (hl.add_const (R x)).hasDerivWithinAt.congr_of_mem (by
        intro y hy
        change L (min y x) + R (max y x) = L y + R x
        rw [min_eq_left hy, max_eq_right hy]) (by exact le_rfl)
    have h₂ : HasDerivWithinAt (fun y => L (min y x) + R (max y x)) l (Set.Ici x) x :=
      (hR.const_add (L x)).hasDerivWithinAt.congr_of_mem (by
        intro y hy
        change L (min y x) + R (max y x) = L x + R y
        rw [min_eq_right hy, max_eq_left hy]) (by exact le_rfl)
    have hU : Set.Iic x ∪ Set.Ici x = Set.univ := by
      ext y
      simp [le_total]
    rw [← hasDerivWithinAt_univ, ← hU]
    exact h₁.union h₂
  · rw [max_eq_left hx.le] at hr
    rw [ite_eq_right (not_le_of_gt hx)]
    apply (hr.const_add (L a)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    change a < y at hy
    simp [min_eq_right hy.le, max_eq_left hy.le]

/-- On each side of the repeated root the real square root is affine. -/
theorem sqrt_quadratic_at_repeated_root {a b c x : ℝ} (hc : 0 < c)
    (hD : b ^ 2 - 4 * a * c = 0) :
    Real.sqrt (a + b * x + c * x ^ 2) = Real.sqrt c * |x - (-b / (2 * c))| := by
  have h : a + b * x + c * x ^ 2 = c * (x - (-b / (2 * c))) ^ 2 := by
    field_simp [ne_of_gt hc]
    linear_combination -hD
  rw [h, Real.sqrt_mul hc.le, Real.sqrt_sq_eq_abs]

end OSR.Toolkit


namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev foldV : String → Expr := .var
abbrev foldA : Expr → Expr → Expr := .app2 .add
abbrev foldM : Expr → Expr → Expr := .app2 .mul
abbrev foldS : Expr → Expr → Expr := .app2 .sub
abbrev foldD : Expr → Expr → Expr := .app2 .div
abbrev foldLog : Expr → Expr := .app1 .ln
abbrev foldRoot (e : Expr) : Expr := .app2 .root e (.int 2)
abbrev foldDisc : Expr := foldS (.pow (foldV "b") (.int 2))
  (foldM (foldM (.int 4) (foldV "a")) (foldV "c"))
abbrev foldCenter : Expr := foldD (.app1 .neg (foldV "b")) (foldM (.int 2) (foldV "c"))
abbrev foldOffset (u : Expr) : Expr := foldA (foldV "d") (foldM (foldV "e") u)
abbrev foldWeight (u : Expr) : Expr := .pow (foldM (foldV "g") u) (foldV "m")
abbrev foldL (u : Expr) : Expr := foldLog (foldS (foldOffset u)
  (foldM (foldM (foldV "f") (foldRoot (foldV "c"))) (foldS u foldCenter)))
abbrev foldR (u : Expr) : Expr := foldLog (foldA (foldOffset u)
  (foldM (foldM (foldV "f") (foldRoot (foldV "c"))) (foldS u foldCenter)))
abbrev foldLCoord : Expr := foldD (foldS (foldA (foldV "x") foldCenter)
  (.app1 .abs (foldS (foldV "x") foldCenter))) (.int 2)
abbrev foldRCoord : Expr := foldD (foldA (foldA (foldV "x") foldCenter)
  (.app1 .abs (foldS (foldV "x") foldCenter))) (.int 2)

abbrev foldSource (weighted : Bool) : CalculusRule := if weighted then
  rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted else
  rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted
abbrev foldWithWeight (weighted : Bool) (e : Expr) : Expr := if weighted then
  foldM (foldWeight (foldV "x")) e else e
abbrev foldCommonConditions : List Condition := [.eq foldDisc (.int 0), .gt (foldV "c") (.int 0),
  .gt (foldOffset foldCenter) (.int 0)]

def foldRealLogRule (r : CalculusRule) (weighted : Bool) : CalculusRule :=
  { r with
    id := r.id ++ "ByClippedAffineLogs", shape := .antiderivSubst, offCutComplex := []
    conditions := foldCommonConditions ++ (if weighted then [.defined (foldWeight foldCenter)] else [])
    integrals := [("I1", foldWithWeight weighted (foldL (foldV "x"))),
      ("I2", foldWithWeight weighted (foldR (foldV "x")))]
    substs := [("I1", foldLCoord), ("I2", foldRCoord)]
    result := foldA (foldV "I1") (foldV "I2") }

/-- The residuals are affine logarithms evaluated at the two clipped coordinates.
At their junction they have the same derivative, even with the power weight. -/
private theorem fold_real_logs_derivative {a b c d e f x : ℝ} (W : ℝ → ℝ)
    {L R : ℝ → ℝ} (hc : 0 < c) (hD : b ^ 2 - 4 * a * c = 0)
    (hL : HasDerivAt L (W (min x (-b / (2*c))) * Real.log
      (d + e * min x (-b / (2*c)) - f * Real.sqrt c * (min x (-b / (2*c)) - (-b / (2*c))))) (min x (-b / (2*c))))
    (hR : HasDerivAt R (W (max x (-b / (2*c))) * Real.log
      (d + e * max x (-b / (2*c)) + f * Real.sqrt c * (max x (-b / (2*c)) - (-b / (2*c))))) (max x (-b / (2*c)))) :
    HasDerivAt (fun y => L (min y (-b / (2*c))) + R (max y (-b / (2*c))))
      (W x * Real.log (d + e*x + f * Real.sqrt (a+b*x+c*x^2))) x := by
  have H := hasDerivAt_sum_clipped hL hR (by intro he; rw [he]; simp)
  apply H.congr_deriv
  rw [sqrt_quadratic_at_repeated_root hc hD]
  by_cases hx : x ≤ -b / (2*c)
  · rw [ite_eq_left hx, min_eq_left hx, abs_of_nonpos (sub_nonpos.mpr hx)]
    congr 2 <;> ring
  · have hx' := le_of_lt (lt_of_not_ge hx)
    rw [ite_eq_right hx, max_eq_left hx', abs_of_nonneg (sub_nonneg.mpr hx')]
    congr 2 <;> ring


local notation "EV(" E ")" => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
local notation "DL(" E ")" => DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)

private theorem fold_real_log_rule_holds (E : HeadInterpretation ℝ) (weighted : Bool) :
    (foldRealLogRule (foldSource weighted) weighted).HoldsOnDomain
      (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      DL(E) (ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E)) (foldSource weighted).body := by
  let r := foldRealLogRule (foldSource weighted) weighted
  change r.HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) DL(E)
    (ConditionHoldsWithPowers _ _) r.body
  simp only [CalculusRule.HoldsOnDomain, r, foldRealLogRule]
  have hx : (foldSource weighted).x = "x" := by cases weighted <;> rfl
  rw [hx]
  intro env hcs t hF
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let z := -b / (2*c)
  let W (y : ℝ) := if weighted then (env "g" * y) ^ env "m" else (1 : ℝ)
  let WD (y : ℝ) := if weighted then (PowerExtension.realWithHeads E).powDefined (env "g" * y) (env "m") else True
  let U (y : ℝ) := d + e*y + f * Real.sqrt (a + b*y + c*y^2)
  let L (y : ℝ) := d + e*y - f * Real.sqrt c * (y-z)
  let R (y : ℝ) := d + e*y + f * Real.sqrt c * (y-z)
  have hc : 0 < c := by
    simpa [foldCommonConditions, ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, c] using
      (hcs (.gt (foldV "c") (.int 0)) (by simp [foldCommonConditions])).2.2
  have hD : b^2 - 4*a*c = 0 := by
    simpa [ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      a, b, c, Real.rpow_natCast] using (hcs (.eq foldDisc (.int 0)) (by simp [foldCommonConditions])).2.2
  have hz : 0 < d + e*z := by
    simpa [ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, d, e, z, b, c] using
      (hcs (.gt (foldOffset foldCenter) (.int 0)) (by simp [foldCommonConditions])).2.2
  have hwn : WD z := by
    cases weighted with
    | false => trivial
    | true =>
      simpa [WD, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, z, b, c] using
        (hcs (.defined (foldWeight foldCenter)) (by simp [foldCommonConditions])).2
  have hSource (y : ℝ) (hy : DL(E) (Function.update env "x" y) (foldSource weighted).body) :
      WD y ∧ 0 < U y := by
    cases weighted <;>
      simp [foldSource, rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
        rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
        rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
        rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, DefinedWithPowers,
        evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, WD, U, a, b, c, d, e, f, Real.rpow_natCast] at hy ⊢
    · exact hy.2
    · exact ⟨hy.1, hy.2.2⟩
  have ht := hSource t hF.self_of_nhds
  have hopen (y : ℝ) (hy : WD y) : ∀ᶠ w in 𝓝 y, WD w := by
    cases weighted with
    | false => exact .of_forall fun _ => trivial
    | true =>
      exact eventually_powDefined_of_continuousAt E (by fun_prop :
        ContinuousAt (fun x : ℝ => env "g" * x) y) hy
  have hLeft : WD (min t z) ∧ 0 < L (min t z) := by
    by_cases h : t ≤ z
    · rw [min_eq_left h]
      refine ⟨ht.1, ?_⟩
      have he : U t = L t := by
        dsimp [U, L]
        rw [sqrt_quadratic_at_repeated_root hc hD, ← (show z = -b / (2*c) by rfl),
          abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      rw [← he]
      exact ht.2
    · simpa [min_eq_right (le_of_not_ge h), L] using And.intro hwn hz
  have hRight : WD (max t z) ∧ 0 < R (max t z) := by
    by_cases h : z ≤ t
    · rw [max_eq_left h]
      refine ⟨ht.1, ?_⟩
      have he : U t = R t := by
        dsimp [U, R]
        rw [sqrt_quadratic_at_repeated_root hc hD, ← (show z = -b / (2*c) by rfl),
          abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      rw [← he]
      exact ht.2
    · simpa [max_eq_right (le_of_not_ge h), R] using And.intro hwn hz
  have hLa : ∀ᶠ y in 𝓝 (min t z), WD y ∧ 0 < L y :=
    (hopen _ hLeft.1).and ((by fun_prop : ContinuousAt L (min t z)).eventually (Ioi_mem_nhds hLeft.2))
  have hRa : ∀ᶠ y in 𝓝 (max t z), WD y ∧ 0 < R y :=
    (hopen _ hRight.1).and ((by fun_prop : ContinuousAt R (max t z)).eventually (Ioi_mem_nhds hRight.2))
  have hlc (y : ℝ) : EV(E) (Function.update env "x" y) foldLCoord = min y z := by
    change (y + z - |y-z|)/2 = _
    by_cases h : y ≤ z
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  have hrc (y : ℝ) : EV(E) (Function.update env "x" y) foldRCoord = max y z := by
    change (y + z + |y-z|)/2 = _
    by_cases h : z ≤ y
    · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h))]; ring
  have hld (y : ℝ) (hy : WD y ∧ 0 < L y) :
      DL(E) (Function.update env "x" y) (foldWithWeight weighted (foldL (foldV "x"))) := by
    cases weighted <;>
      simpa [WD, L, z, b, c, d, e, f, foldWithWeight, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, intValue?_eq_some_iff, hc.le, ne_of_gt hc] using hy
  have hrd (y : ℝ) (hy : WD y ∧ 0 < R y) :
      DL(E) (Function.update env "x" y) (foldWithWeight weighted (foldR (foldV "x"))) := by
    cases weighted <;>
      simpa [WD, R, z, b, c, d, e, f, foldWithWeight, DefinedWithPowers,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, intValue?_eq_some_iff, hc.le, ne_of_gt hc] using hy
  have hls (y : ℝ) : substitutedValueAtWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      [("I1", foldLCoord), ("I2", foldRCoord)] "x" "I1" y = min y z := hlc y
  have hrs (y : ℝ) : substitutedValueAtWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env
      [("I1", foldLCoord), ("I2", foldRCoord)] "x" "I2" y = max y z := hrc y
  have hcoords (y : ℝ) : DL(E) (Function.update env "x" y) foldLCoord ∧ DL(E) (Function.update env "x" y) foldRCoord := by
    simp [DefinedWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update, intValue?_eq_some_iff,
      c, ne_of_gt hc]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · refine ⟨.of_forall fun y g hg => ?_, ?_⟩
      · have he : g = foldLCoord := by simpa using hg.symm
        rw [he]; exact (hcoords y).1
      · rw [hls]; exact hLa.mono hld
    · refine ⟨.of_forall fun y g hg => ?_, ?_⟩
      · have he : g = foldRCoord := Option.some.inj hg.symm
        rw [he]; exact (hcoords y).2
      · rw [hrs]; exact hRa.mono hrd
  · intro Φ hΦ
    refine ⟨.of_forall fun _ => ⟨trivial, trivial⟩, ?_⟩
    have hΦL := hΦ ("I1", foldWithWeight weighted (foldL (foldV "x"))) (List.mem_cons_self ..)
    have hΦR := hΦ ("I2", foldWithWeight weighted (foldR (foldV "x"))) (by simp)
    simp only [Prod.fst, Prod.snd, hls] at hΦL
    simp only [Prod.fst, Prod.snd, hrs] at hΦR
    have hLV : HasDerivAt (Φ "I1") (W (min t z) * Real.log (L (min t z))) (min t z) := by
      cases weighted <;> simpa [foldWithWeight, W, L, z, b, c, d, e, f, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update] using hΦL
    have hRV : HasDerivAt (Φ "I2") (W (max t z) * Real.log (R (max t z))) (max t z) := by
      cases weighted <;> simpa [foldWithWeight, W, R, z, b, c, d, e, f, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update] using hΦR
    have HH : HasDerivAt (fun y => Φ "I1" (min y z) + Φ "I2" (max y z)) (W t * Real.log (U t)) t :=
      fold_real_logs_derivative W hc hD hLV hRV
    refine (HH.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [foldSource, ite_true, ite_false, evalWithPowers]
      change Φ "I1" (substitutedValueAtWithPowers _ _ env _ _ _ y) +
        Φ "I2" (substitutedValueAtWithPowers _ _ env _ _ _ y) = _
      rw [hls, hrs]
    · cases weighted <;> simp [foldSource,
        rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
        rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted,
        rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReduction,
        rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReduction, W, U, a, b, c, d, e, f,
        evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Function.update, Real.rpow_natCast]

/-- At a real repeated root use the affine logarithm from each side. -/
def rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs : CalculusRule :=
  { foldRealLogRule rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionAsPrinted false with
    shape := .antiderivSubst
    id := "integration.rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:16"
    conditions := foldCommonConditions }

theorem rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs_holds_real : rubi03_05Rule016LogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs.HoldsForAllExponents .real :=
  fold_real_log_rule_holds .none false

/-- At a real repeated root use the affine logarithm from each side. -/
def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs : CalculusRule :=
  { foldRealLogRule rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionAsPrinted true with
    shape := .antiderivSubst
    id := "integration.rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:3 Logarithms/3.5 Miscellaneous logarithms.m:18"
    conditions := foldCommonConditions ++ [.defined (foldWeight foldCenter)] }

def rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs.heads : List HeadSemantics := []

theorem rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs_holds_real :
    rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs.HoldsForAllExponentsWithHeads rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs.heads .real := by
  exact ⟨by simp [AllHeadsHaveMeaning, rubi03_05Rule018XPowerTimesLogOfSumOfXAndSqrtQuadraticReductionByClippedAffineLogs.heads],
    fun E _ => fold_real_log_rule_holds E true⟩

end OSR.Rubi

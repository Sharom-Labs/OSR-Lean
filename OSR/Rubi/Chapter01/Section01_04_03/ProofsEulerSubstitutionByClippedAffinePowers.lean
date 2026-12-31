module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsAtRepeatedEulerRoots
public import OSR.Toolkit.ClippedAffineBranches
import OSR.Toolkit.EulerShiftCovers

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev eulerNestedPower (u : Expr) : Expr :=
  .pow (foldA (foldV "g") (foldM (foldV "h") (.pow u (foldV "n")))) (foldV "p")

abbrev eulerL (u : Expr) : Expr := foldS (foldOffset u)
  (foldM (foldM (foldV "f") (foldRoot (foldV "c"))) (foldS u foldCenter))
abbrev eulerR (u : Expr) : Expr := foldA (foldOffset u)
  (foldM (foldM (foldV "f") (foldRoot (foldV "c"))) (foldS u foldCenter))

abbrev eulerFoldConditions : List Condition := [
  .eq foldDisc (.int 0), .gt (foldV "c") (.int 0),
  .defined (eulerNestedPower (foldOffset foldCenter))]

/-- At a repeated real root, integrate the two affine pieces at clipped coordinates.
The two derivatives agree at the junction, including when one piece is constant. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers : CalculusRule :=
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted with
    id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers"
    shape := .antiderivSubst
    conditions := eulerFoldConditions
    integrals := [("I1", eulerNestedPower (eulerL (foldV "x"))),
      ("I2", eulerNestedPower (eulerR (foldV "x")))]
    substs := [("I1", foldLCoord), ("I2", foldRCoord)]
    result := foldA (foldV "I1") (foldV "I2") }

local notation "foldRealEulerRule" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers

local notation "EV(" E ")" => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
local notation "DL(" E ")" => DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)

private theorem fold_real_euler_rule_holds (E : HeadInterpretation ℝ) :
    (foldRealEulerRule).HoldsOnDomain
      (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      DL(E) (ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E)) rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.body := by
  let r := foldRealEulerRule
  change r.HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) DL(E)
    (ConditionHoldsWithPowers _ _) r.body
  simp only [CalculusRule.HoldsOnDomain, r, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution]
  intro env hcs t hF
  let a := env "a"
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let e := env "e"
  let f := env "f"
  let z := -b / (2*c)
  let P := PowerExtension.realWithHeads E
  let F (u : ℝ) := P.pow (env "g" + env "h" * P.pow u (env "n")) (env "p")
  let FD (u : ℝ) := P.powDefined u (env "n") ∧
    P.powDefined (env "g" + env "h" * P.pow u (env "n")) (env "p")
  let U (y : ℝ) := d + e*y + f * Real.sqrt (a + b*y + c*y^2)
  let L (y : ℝ) := d + e*y - f * Real.sqrt c * (y-z)
  let R (y : ℝ) := d + e*y + f * Real.sqrt c * (y-z)
  have hc : 0 < c := by
    simpa [eulerFoldConditions, ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, c] using
      (hcs (.gt (foldV "c") (.int 0)) (by simp [eulerFoldConditions])).2.2
  have hD : b^2 - 4*a*c = 0 := by
    simpa [ConditionHoldsWithPowers, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      a, b, c, Real.rpow_natCast] using (hcs (.eq foldDisc (.int 0)) (by simp [eulerFoldConditions])).2.2
  have hz : FD (d + e*z) := by
    simpa [FD, P, eulerNestedPower, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, d, e, z, b, c,
      ne_of_gt hc] using (hcs (.defined (eulerNestedPower (foldOffset foldCenter))) (by simp [eulerFoldConditions]))
  have ht : FD (U t) := by
    have hs := hF.self_of_nhds
    simp [FD, P, U, a, b, c, d, e, f, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      DefinedWithPowers, evalWithPowers, Function.update, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, intValue?_eq_some_iff,
      Real.rpow_natCast] at hs ⊢
    exact ⟨hs.1.2, hs.2⟩
  have hopen {G : ℝ → ℝ} {y : ℝ} (hG : ContinuousAt G y) (hy : FD (G y)) :
      ∀ᶠ w in 𝓝 y, FD (G w) := by
    have h1 := eventually_powDefined_of_continuousAt E hG hy.1
    have hn : G y ≠ 0 := hy.1.elim (fun h => ne_of_gt h) And.left
    have h2 : ContinuousAt (fun w => env "g" + env "h" * (G w) ^ env "n") y :=
      ((Real.continuousAt_rpow_const _ _ (.inl hn)).comp hG |>.const_mul _).const_add _
    exact h1.and (eventually_powDefined_of_continuousAt E h2 hy.2)
  have hUL (h : t ≤ z) : U t = L t := by
    dsimp [U, L]
    rw [sqrt_quadratic_at_repeated_root hc hD, ← (show z = -b / (2*c) by rfl),
      abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  have hUR (h : z ≤ t) : U t = R t := by
    dsimp [U, R]
    rw [sqrt_quadratic_at_repeated_root hc hD, ← (show z = -b / (2*c) by rfl),
      abs_of_nonneg (sub_nonneg.mpr h)]
    ring
  have hLeft : FD (L (min t z)) := by
    by_cases h : t ≤ z
    · rwa [min_eq_left h, ← hUL h]
    · simpa [min_eq_right (le_of_not_ge h), L] using hz
  have hRight : FD (R (max t z)) := by
    by_cases h : z ≤ t
    · rwa [max_eq_left h, ← hUR h]
    · simpa [max_eq_right (le_of_not_ge h), R] using hz
  have hLa := hopen (G := L) (by fun_prop) hLeft
  have hRa := hopen (G := R) (by fun_prop) hRight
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
  have hld (y : ℝ) (hy : FD (L y)) :
      DL(E) (Function.update env "x" y) (eulerNestedPower (eulerL (foldV "x"))) := by
    simpa [FD, P, L, eulerNestedPower, eulerL, z, b, c, d, e, f, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Function.update, intValue?_eq_some_iff, hc.le, ne_of_gt hc] using hy
  have hrd (y : ℝ) (hy : FD (R y)) :
      DL(E) (Function.update env "x" y) (eulerNestedPower (eulerR (foldV "x"))) := by
    simpa [FD, P, R, eulerNestedPower, eulerR, z, b, c, d, e, f, DefinedWithPowers,
      evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      Function.update, intValue?_eq_some_iff, hc.le, ne_of_gt hc] using hy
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
    have hΦL := hΦ ("I1", eulerNestedPower (eulerL (foldV "x"))) (List.mem_cons_self ..)
    have hΦR := hΦ ("I2", eulerNestedPower (eulerR (foldV "x"))) (by simp)
    simp only [Prod.fst, Prod.snd, hls] at hΦL
    simp only [Prod.fst, Prod.snd, hrs] at hΦR
    have hLV : HasDerivAt (Φ "I1") (F (L (min t z))) (min t z) := by
      simpa [eulerNestedPower, eulerL, F, P, L, z, b, c, d, e, f, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update] using hΦL
    have hRV : HasDerivAt (Φ "I2") (F (R (max t z))) (max t z) := by
      simpa [eulerNestedPower, eulerR, F, P, R, z, b, c, d, e, f, evalWithPowers,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Function.update] using hΦR
    have HH := hasDerivAt_sum_clipped hLV hRV (by intro he; rw [he]; simp [L, R])
    refine (HH.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · change Φ "I1" (substitutedValueAtWithPowers _ _ env _ _ _ y) +
        Φ "I2" (substitutedValueAtWithPowers _ _ env _ _ _ y) = _
      rw [hls, hrs]
    · have hV : F (U t) = EV(E) (Function.update env "x" t) rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.body := by
        simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, F, P, U, a, b, c, d, e, f,
          evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
          PowerExtension.realWithHeads, Function.update, Real.rpow_natCast]
      change _ = EV(E) (Function.update env "x" t) rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.body
      rw [← hV]
      by_cases h : t ≤ z
      · rw [ite_eq_left h, min_eq_left h, hUL h]
      · have h' := le_of_lt (lt_of_not_ge h)
        rw [ite_eq_right h, max_eq_left h', hUR h']

def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers.heads : List HeadSemantics := []

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers_holds_real :
    rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers.HoldsForAllExponentsWithHeads
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByClippedAffinePowers.heads],
    fun E _ => fold_real_euler_rule_holds E⟩

end OSR.Rubi

module

public import OSR.Rubi.Chapter01.Section01_04_03.ProofsAtRepeatedEulerRoots
public import OSR.Toolkit.ClippedAffineBranches
import OSR.FractionalPower.WithExt
import OSR.Toolkit.EulerFoldParts
import OSR.Toolkit.EulerShiftCovers

@[expose] public noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

abbrev eulerFoldSqrt : Expr := foldRoot (foldA (foldA (foldV "a") (foldM (foldV "b") (foldV "x")))
  (foldM (foldV "c") (.pow (foldV "x") (.int 2))))
abbrev eulerFoldY : Expr := foldA (foldOffset (foldV "x")) (foldM (foldV "f") eulerFoldSqrt)
abbrev eulerFoldBase (y : Expr) : Expr := foldA (foldV "g") (foldM (foldV "h") (.pow y (foldV "n")))
abbrev eulerFoldResidual : Expr :=
  foldM (foldS (foldV "x") (foldOffset foldCenter))
    (foldM (foldM (foldV "p") (.pow (eulerFoldBase (foldV "x")) (foldS (foldV "p") (.int 1))))
      (foldM (foldV "h") (foldM (foldV "n") (.pow (foldV "x") (foldS (foldV "n") (.int 1))))))
abbrev eulerFoldBalance : Condition := .eq (.pow (foldV "e") (.int 2))
  (foldM (foldV "c") (.pow (foldV "f") (.int 2)))
abbrev eulerFoldPartsConditions : List Condition :=
  [.eq foldDisc (.int 0), .gt (foldV "c") (.int 0), eulerFoldBalance, .ne (foldV "e") (.int 0)]

/-- Integration by parts at a repeated quadratic root requires the nested power
only at the current coordinate, not at the fold. The residual's factor `y-y₀`
makes the result differentiable wherever the fold is itself in the source. -/
def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts : CalculusRule :=
  { rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted with
    id := "integration.rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts"
    shape := .antiderivSubst
    x := "x"
    conditions := eulerFoldPartsConditions
    integrals := [("I1", eulerFoldResidual)]
    substs := [("I1", eulerFoldY)]
    result := foldS (foldM (foldS (foldV "x") foldCenter)
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted.body)
      (foldM (foldD (.int 1) (foldM (.int 2) (foldV "e"))) (foldV "I1")) }

local notation "foldPartsRule" => rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts
local notation "EV(" E ")" => evalWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
local notation "DL(" E ")" => DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)

private theorem euler_fold_parts_real (E : HeadInterpretation ℝ) :
    (foldPartsRule).HoldsOnDomain (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) DL(E) (ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation E)
        (PowerExtension.realWithHeads E)) (foldPartsRule).body := by
  simp only [CalculusRule.HoldsOnDomain, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts]
  change ∀ env, _ → ∀ t, (∀ᶠ v in 𝓝 t, DL(E) (Function.update env "x" v) (foldPartsRule).body) → _
  intro env hcs t hF
  let a := env "a"; let b := env "b"; let c := env "c"
  let d := env "d"; let e := env "e"; let f := env "f"
  let z := -b / (2*c)
  let u := d + e*z
  let Y (x : ℝ) := d + e*x + f * Real.sqrt (a + b*x + c*x^2)
  let Y' (x : ℝ) := u + e*(x-z) + (f * Real.sqrt c)*|x-z|
  let P := PowerExtension.realWithHeads E
  let B (x : ℝ) := env "g" + env "h" * P.pow x (env "n")
  let F (x : ℝ) := P.pow (B x) (env "p")
  let F' (x : ℝ) := env "p" * P.pow (B x) (env "p"-1) * (env "h" * (env "n" * P.pow x (env "n"-1)))
  let FD (x : ℝ) := P.powDefined x (env "n") ∧ P.powDefined (B x) (env "p")
  have K := PowerDerivativeLaws.realWithHeads E
  have hc : 0 < c := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, c] using
      (hcs (.gt (foldV "c") (.int 0)) (by simp [eulerFoldPartsConditions])).2.2
  have hD : b^2 - 4*a*c = 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
      PowerExtension.realWithHeads, a, b, c, Real.rpow_natCast] using
      (hcs (.eq foldDisc (.int 0)) (by simp [eulerFoldPartsConditions])).2.2
  have he : e ≠ 0 := by
    simpa [evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, e] using
      (hcs (.ne (foldV "e") (.int 0)) (by simp [eulerFoldPartsConditions])).2.2
  have hb : (f * Real.sqrt c)^2 = e^2 := by
    have h := (hcs eulerFoldBalance (by simp [eulerFoldPartsConditions])).2.2
    have h' : e^2 = c*f^2 := by
      simpa [eulerFoldBalance, evalWithPowers, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation,
        PowerExtension.realWithHeads, c, e, f, Real.rpow_natCast] using h
    rw [h', mul_pow, Real.sq_sqrt hc.le, mul_comm]
  have hY (x : ℝ) : Y x = Y' x := by
    dsimp [Y, Y', u, z]
    rw [sqrt_quadratic_at_repeated_root hc hD]
    ring
  have hQ (x : ℝ) : 0 ≤ a + b*x + c*x^2 := by
    have h : a + b*x + c*x^2 = c*(x-z)^2 := by
      dsimp [z]; field_simp [ne_of_gt hc]; linear_combination -hD
    rw [h]; positivity
  have hFD : FD (Y t) := by
    have h := hF.self_of_nhds
    simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      FD, B, P, Y, a, b, c, d, e, f, DefinedWithPowers, evalWithPowers, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      intValue?_eq_some_iff, Real.rpow_natCast, hQ t] at h ⊢
    exact ⟨h.1.2, h.2⟩
  have hOpen : ∀ᶠ w in 𝓝 (Y t), FD w := by
    have hn := K.ne_zero _ _ hFD.1
    refine (K.defined_nhds _ _ hFD.1).and (eventually_powDefined_of_continuousAt E ?_ hFD.2)
    exact ((Real.continuousAt_rpow_const _ _ (.inl hn)).const_mul _).const_add _
  have hSub (x : ℝ) : substitutedValueAtWithPowers (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) env [("I1", eulerFoldY)] "x" "I1" x = Y x := by
    simp [substitutedValueAtWithPowers, eulerFoldY, eulerFoldSqrt, evalWithPowers, Function.update,
      FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
      Y, a, b, c, d, e, f, Real.rpow_natCast]
  have hBody (x : ℝ) : EV(E) (Function.update env "x" x) (foldPartsRule).body = F (Y x) := by
    simp [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
      rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
      F, B, P, Y, a, b, c, d, e, f, evalWithPowers, Function.update, FieldInterpretation.real,
      FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads, Real.rpow_natCast]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    refine ⟨.of_forall fun x w hw => ?_, ?_⟩
    · have hw' : w = eulerFoldY := Option.some.inj hw.symm
      rw [hw']
      simp [eulerFoldY, eulerFoldSqrt, DefinedWithPowers, evalWithPowers, Function.update,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, PowerExtension.realWithHeads,
        intValue?_eq_some_iff, Real.rpow_natCast, a, b, c, hQ x]
    · change ∀ᶠ w in 𝓝 (substitutedValueAtWithPowers _ _ env [("I1", eulerFoldY)] "x" "I1" t), _
      rw [hSub]
      filter_upwards [hOpen] with w hw
      have hn := K.defined_sub_one hw.1
      have hp := K.defined_sub_one hw.2
      simp [eulerFoldResidual, eulerFoldBase, DefinedWithPowers, evalWithPowers, Function.update,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, B, P, z, b, c, ne_of_gt hc] at hn hp ⊢
      exact ⟨⟨hw.1, hp⟩, hn⟩
  · intro Φ hΦ
    have hJ := hΦ ("I1", eulerFoldResidual) (List.mem_singleton_self _)
    simp only [Prod.fst, Prod.snd, hSub] at hJ
    have hJ' : HasDerivAt (Φ "I1") ((Y t-u) * F' (Y t)) (Y t) := by
      simpa [eulerFoldResidual, eulerFoldBase, F', B, P, u, d, e, z, b, c,
        evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hJ
    have hdF : HasDerivAt F (F' (Y t)) (Y t) := K.hasDerivAt_binomial_pow_sub_one hFD.1 hFD.2
    rw [hY t] at hdF hJ'
    have h := hasDerivAt_euler_fold_parts he hb hdF hJ'
    refine ⟨hF.mono fun x hx => ?_, ?_⟩
    · simp [DefinedWithPowers, evalWithPowers, Function.update,
        assignmentWithSubstitutedIntegralValuesWithPowers, FieldInterpretation.real,
        FieldInterpretation.withHeadInterpretation,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution,
        ne_of_gt hc, he, c, e] at hx ⊢
      simpa [rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution, DefinedWithPowers,
        evalWithPowers, Function.update, FieldInterpretation.real, FieldInterpretation.withHeadInterpretation] using hx
    · refine (h.congr_deriv ((congrArg F (hY t)).symm.trans (hBody t).symm)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x => ?_)
      have hy := congrArg (fun w => (x-z) * F w - (2*e)⁻¹ * Φ "I1" w) (hY x)
      simpa [foldS, foldM, foldD, foldV, foldCenter, z, b, c, e, Function.update, F, B, P, Y, Y',
        a, d, f, assignmentWithSubstitutedIntegralValuesWithPowers, evalWithPowers, one_div,
        FieldInterpretation.real, FieldInterpretation.withHeadInterpretation, Real.rpow_natCast,
        PowerExtension.realWithHeads, substitutedValueAtWithPowers, eulerFoldY, eulerFoldSqrt,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionAsPrinted,
        rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitution] using hy

def rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts.heads : List HeadSemantics := []

theorem rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts_holds_real :
    (foldPartsRule).HoldsForAllExponentsWithHeads rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule016PowerOfBinomialInSumOfXAndSqrtQuadraticSubstitutionByFoldParts.heads],
    fun E _ => euler_fold_parts_real E⟩

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_03_04.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules034To052WithPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_04.StatedRules105To120WithPowersOfXAndQuadraticBinomial
public import OSR.Toolkit.InverseTangentValues
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.InverseSecantSubstitution

/-!
# Substitution by the inverse tangent with the constants inside the powers

Rubi 4.17.3.0 5.3.4 #43, #44, #107, #108, #109 and #110 take the constants `c` and `d` out of the powers of `x` and `d + e x^2`, for integer or half-integer exponents or `d > 0`.
The variants `ScaleInsidePower` keep them inside, and then nothing is asked of the exponents, over ℝ and ℂ.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `(d/sin(y)^2)^q/sin(y)^2` in place of `d^q/sin(y)^(2 (q + 1))` in the new integral: no condition on `q`. -/
def rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower : CalculusRule := { rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution with
  id := rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  description := "Rubi 4.17.3.0 5.3.4 #43, with the constant d inside the power, for every q" }

/-- The heads `rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.conditions rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.body rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.result rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.integrals rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower, rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.arctan ((env "c" * v)⁻¹), fun v => (1 + (env "c" * v)⁻¹ ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun _ => -1 * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + (env "c" * t)⁻¹ ^ 2) 2 with hs0
  have B0 : I.sin (I.arctan ((env "c" * t)⁻¹)) ≠ 0 := by
    rw [a1]
    exact mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0)
  have eU : env "d" * (I.sin (I.arctan ((env "c" * t)⁻¹)) ^ 2)⁻¹ = env "d" + env "e" * t ^ 2 := by
    rw [a1, mul_pow, inv_pow, inv_pow, s2, he]
    field_simp
    ring
  have r2 := mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0))
  have B2 := pow_ne_zero 2 B0
  simp only [eU]
  refine ⟨hd, r2, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [a1, ← s2]
     field_simp)

theorem rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads], fun E _ => rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

/-- `(d/sin(y)^2)^q/sin(y)^2` in the new integral of the substitution `y = arctan(1/(c x))`, and no square root in front: no condition on `q`. -/
def rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower : CalculusRule := { rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution with
  id := rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  description := "Rubi 4.17.3.0 5.3.4 #44, with the constant d inside the power, for every q" }

/-- The heads `rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.conditions rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.body rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.result rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.integrals rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.substs := 
  rubi05_03_04Rule043QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws L V hM

theorem rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads], fun E _ => rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule044QuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

/-- `(sin(y)/(c cos(y)))^m (d/cos(y)^2)^q/cos(y)^2` in place of `d^q sin(y)^m/(c^(m + 1) cos(y)^(m + 2 (q + 1)))` in the new integral: no condition on `m` and `q`. -/
def rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower : CalculusRule := { rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution with
  id := rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.pow (.var "c") (.int (-1))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .sin (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .cos (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .cos (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .cos (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "c") (.int 0)]
  description := "Rubi 4.17.3.0 5.3.4 #107, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.conditions rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.body rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.result rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.integrals rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitution] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, c0⟩ := hc
  refine ⟨fun v => I.arctan (env "c" * v), fun v => (1 + (env "c" * v) ^ 2)⁻¹ * env "c", fun _ => (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined (env "c" * t) := by tauto
  have hu : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + (env "c" * t) ^ 2) 2 with hs0
  have B0 : I.cos (I.arctan (env "c" * t)) ≠ 0 := by
    rw [a2]
    exact inv_ne_zero r0
  have eU : env "d" * (I.cos (I.arctan (env "c" * t)) ^ 2)⁻¹ = env "d" + env "e" * t ^ 2 := by
    rw [a2, inv_pow, s2, he]
    field_simp
  have eX : I.sin (I.arctan (env "c" * t)) * (env "c" * I.cos (I.arctan (env "c" * t)))⁻¹ = t := by
    rw [a1, a2]
    field_simp
  have r2 := mul_ne_zero (inv_ne_zero r1) c0
  have B2 := pow_ne_zero 2 B0
  have cB := mul_ne_zero c0 B0
  simp only [eU, eX]
  refine ⟨hd, r2, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [a2, ← s2]
     field_simp)

theorem rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.heads rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.heads], fun E _ => rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.heads rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

/-- `(sin(y)/(c cos(y)))^m (d/cos(y)^2)^q/cos(y)^2` in the new integral of the substitution `y = arctan(c x)`, and no square root in front: no condition on `m` and `q`. -/
def rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower : CalculusRule := { rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting with
  id := rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewriting.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.pow (.var "c") (.int (-1))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .sin (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .cos (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .cos (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .cos (.var "x")) (.int 2)) (.int (-1)))))]
  substs := [("I1", (.app1 .arctan (.app2 .mul (.var "c") (.var "x"))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d")), .ne (.var "c") (.int 0)]
  shape := .antiderivSubst
  offCutComplex := [(.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "x")) (.int 2)))]
  description := "Rubi 4.17.3.0 5.3.4 #108, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.conditions rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.body rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.result rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.integrals rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.substs := 
  rubi05_03_04Rule107XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanSubstitutionScaleInsidePower_holds_of_laws L V hM

theorem rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.heads rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.heads], fun E _ => rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.heads rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule108XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArctanRewritingScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

/-- `(cos(y)/(c sin(y)))^m (d/sin(y)^2)^q/sin(y)^2` in place of `d^q cos(y)^m/(c^(m + 1) sin(y)^(m + 2 (q + 1)))` in the new integral: no condition on `m` and `q`. -/
def rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower : CalculusRule := { rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution with
  id := rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .cos (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  description := "Rubi 4.17.3.0 5.3.4 #109, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.conditions rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.body rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.result rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.integrals rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.substs := by
  refine L.substitution_open_map_near hM fun env hc => ?_
  simp only [rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution] at hc ⊢
  read_rule at hc ⊢
  have he := hc
  refine ⟨fun v => I.arctan ((env "c" * v)⁻¹), fun v => (1 + (env "c" * v)⁻¹ ^ 2)⁻¹ * (-(env "c") / (env "c" * v) ^ 2), fun _ => -1 * (env "c")⁻¹, fun _ => rfl, fun _ _ => by ring, fun t ht hN => ?_⟩
  have hf : I.arctanDefined ((env "c" * t)⁻¹) := by tauto
  have u0 : env "c" * t ≠ 0 := by tauto
  have c0 : env "c" ≠ 0 := left_ne_zero_of_mul u0
  have t0 : t ≠ 0 := right_ne_zero_of_mul u0
  have h1 : HasDerivAt (fun v => env "c" * v) (env "c") t := by simpa using (hasDerivAt_id' t).const_mul (env "c")
  have hu : HasDerivAt (fun v => (env "c" * v)⁻¹) (-(env "c") / (env "c" * t) ^ 2) t := h1.fun_inv u0
  have hr := V.root _ hf
  have r1 := V.ne _ hf
  have r0 := L.root_ne_zero hr r1
  have s2 := L.root_sq _ hr
  have hd := (V.arctan _ hf).comp t hu
  have a1 := V.sin _ hf
  have a2 := V.cos _ hf
  set s := I.root (1 + (env "c" * t)⁻¹ ^ 2) 2 with hs0
  have B0 : I.sin (I.arctan ((env "c" * t)⁻¹)) ≠ 0 := by
    rw [a1]
    exact mul_ne_zero (inv_ne_zero u0) (inv_ne_zero r0)
  have eU : env "d" * (I.sin (I.arctan ((env "c" * t)⁻¹)) ^ 2)⁻¹ = env "d" + env "e" * t ^ 2 := by
    rw [a1, mul_pow, inv_pow, inv_pow, s2, he]
    field_simp
    ring
  have eX : I.cos (I.arctan ((env "c" * t)⁻¹)) * (env "c" * I.sin (I.arctan ((env "c" * t)⁻¹)))⁻¹ = t := by
    rw [a1, a2]
    field_simp
  have r2 := mul_ne_zero (inv_ne_zero r1) (div_ne_zero (neg_ne_zero.2 c0) (pow_ne_zero 2 u0))
  have B2 := pow_ne_zero 2 B0
  have cB := mul_ne_zero c0 B0
  simp only [eU, eX]
  refine ⟨hd, r2, hasDerivAt_const _ _, ?_⟩
  repeat' apply And.intro
  all_goals first
  | assumption
  | tauto
  | (rw [a1, ← s2]
     field_simp)

theorem rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads], fun E _ => rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

/-- `(cos(y)/(c sin(y)))^m (d/sin(y)^2)^q/sin(y)^2` in the new integral of the substitution `y = arctan(1/(c x))`, and no square root in front: no condition on `m` and `q`. -/
def rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower : CalculusRule := { rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution with
  id := rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitution.id ++ "ScaleInsidePower"
  result := (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "c") (.int (-1)))) (.var "I1"))
  integrals := [("I1", (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.var "p")) (.pow (.app2 .mul (.app1 .cos (.var "x")) (.pow (.app2 .mul (.var "c") (.app1 .sin (.var "x"))) (.int (-1)))) (.var "m"))) (.pow (.app2 .mul (.var "d") (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))) (.var "q"))) (.pow (.pow (.app1 .sin (.var "x")) (.int 2)) (.int (-1)))))]
  conditions := [.eq (.var "e") (.app2 .mul (.pow (.var "c") (.int 2)) (.var "d"))]
  description := "Rubi 4.17.3.0 5.3.4 #110, with the constants c and d inside the powers, for every m and q" }

/-- The heads `rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower` uses, with their registered meanings. -/
def rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads : List HeadSemantics := []

theorem rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) (V : CosSinOfArctanLaws I) (hM : NonzeroDerivativeMapsAreOpen 𝕜) :
    SubstitutionHoldsForAllExponents I P "x" rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.conditions rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.body rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.result rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.integrals rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.substs := 
  rubi05_03_04Rule109XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws L V hM

theorem rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads], fun E _ => rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.realWithHeads E) (.realWithHeads E) nonzeroDerivativeMapsAreOpen_real⟩

/-- Off the branch cut of `arctan`, over ℂ. -/
theorem rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower.heads])
    (fun E _ => branchCutsAreThin_arctan_inv (by decide) (by decide)) fun E _ =>
      rubi05_03_04Rule110XPowerTimesQuadraticBinomialPowerTimesPowerOfLinearInArccotSubstitutionScaleInsidePower_holds_of_laws (.complex_away_from_log_cut E) (.complex_away_from_log_cut E) nonzeroDerivativeMapsAreOpen_complex

end OSR.Rubi

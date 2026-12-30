module

public import OSR.Rubi.Chapter01.Section01_02_01_01.ProofsRule024AndUnreleasedRule019OfQuadraticPowerInClosedForm
public import OSR.Toolkit.VariantCoverage
import OSR.FractionalPower.PrincipalValues.ThinCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.LinearCombination
import OSR.Toolkit.PrincipalListedCuts
import OSR.Toolkit.QuadraticHypergeometric

@[expose] public section
noncomputable section

/-! # Opposite-root Gauss charts for quadratic powers

Changing the sign of the stationary discriminant root sends `z` to
`1-z`. Thus the two arguments cannot both lie on the Gauss cut.
The source power is never factored; a single principal power of the
original quadratic is retained on both charts.
-/
namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace QuadraticGaussOppositeCharts

abbrev v := Expr.var
abbrev z := Expr.int
abbrev add := Expr.app2 .add
abbrev sub := Expr.app2 .sub
abbrev mul := Expr.app2 .mul
abbrev divE := Expr.app2 .div
abbrev powE := Expr.pow
abbrev neg := Expr.app1 .neg
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev p := v "p"
abbrev x := v "x"
abbrev quadraticExpr := add (add a (mul b x)) (mul c (powE x (z 2)))
abbrev disc := add (powE b (z 2)) (mul (mul (mul (z (-1)) (z 4)) a) c)
abbrev orderTest := Condition.nint (mul (z 4) p)
abbrev discTest := Condition.ne disc (z 0)
abbrev nonzeroLead := Condition.ne c (z 0)
abbrev tests := [discTest, orderTest, nonzeroLead]
abbrev q (flip : Bool) := if flip then neg quadraticHypergeometricRoot else quadraticHypergeometricRoot
abbrev gaussArgument (flip : Bool) := divE (add (add b (q flip)) (mul (mul (z 2) c) x)) (mul (z 2) (q flip))
abbrev cut (flip : Bool) := sub (z 1) (gaussArgument flip)
abbrev orderPlusOne := add p (z 1)
abbrev gaussHead (flip : Bool) : Expr := .head ⟨"rubi1", "Hypergeometric2F1"⟩
  (.args [neg p, orderPlusOne, add p (z 2), gaussArgument flip])
abbrev result (flip : Bool) :=
  mul (divE (neg (powE quadraticExpr orderPlusOne)) (mul (mul (q flip) orderPlusOne) (powE (cut flip) orderPlusOne))) (gaussHead flip)
abbrev parent := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm

/-- The discriminant test is enough for a stationary root over ℂ. -/
def chart (flip : Bool) : CalculusRule := { parent with
  id := parent.id ++ if flip then "OnOppositeRootChart" else "OnPrincipalRootChart"
  conditions := tests
  result := result flip
  offCutComplex := [cut flip] }

abbrev heads := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads

local notation "J" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "P" E => PowerExtension.complexWithHeads E
local notation "V" => PrincipalDomain.complex
abbrev atPoint (env : String → ℂ) (t : ℂ) := Function.update env "x" t

abbrev radicand (env : String → ℂ) := env "b"^2-4*env "a"*env "c"
abbrev k (env : String → ℂ) (flip : Bool) :=
  if flip then -ComplexFunctions.sqrt (radicand env) else ComplexFunctions.sqrt (radicand env)
abbrev gauss (env : String → ℂ) (flip : Bool) (t : ℂ) :=
  (env "b"+k env flip+2*env "c"*t)/(2*k env flip)
abbrev powerBase (env : String → ℂ) (t : ℂ) := env "a"+env "b"*t+env "c"*t^2

/-- Each square root has the same square, including on the stationary cut. -/
theorem k_sq (env : String → ℂ) (flip : Bool) : k env flip ^ 2 = radicand env := by
  have hs : ComplexFunctions.sqrt (radicand env) ^ 2 = radicand env :=
    Complex.cpow_ofNat_inv_pow (radicand env) 2
  cases flip <;> simpa [k] using hs

theorem k_ne_zero {env : String → ℂ} (h : radicand env ≠ 0) (flip : Bool) : k env flip ≠ 0 :=
  fun hk => h (by rw [← k_sq env flip, hk]; norm_num)

/-- Switching roots exchanges the two arguments and hence the two cut bases. -/
theorem opposite_argument {env : String → ℂ} (hd : radicand env ≠ 0) (t : ℂ) :
    gauss env true t = 1 - gauss env false t := by
  have hn := k_ne_zero hd false
  change ComplexFunctions.sqrt (radicand env) ≠ 0 at hn
  simp only [gauss, k, Bool.false_eq_true, ite_false, ite_true]
  field_simp; ring

/-- It is impossible for both `z` and `1-z` to be nonpositive reals. -/
theorem complementary_slit (u : ℂ) : u ∈ Complex.slitPlane ∨ 1-u ∈ Complex.slitPlane := by
  by_cases hu : u ∈ Complex.slitPlane
  · exact Or.inl hu
  · have hr := not_lt.mp (fun h => hu (Complex.mem_slitPlane_iff.mpr (Or.inl h)))
    right
    apply Complex.mem_slitPlane_iff.mpr
    left
    simp only [Complex.sub_re, Complex.one_re]
    linarith

/-- At a covered point, the same chart works in a whole neighborhood. -/
theorem some_chart_near {env : String → ℂ} (hd : radicand env ≠ 0) (t : ℂ) :
    ∃ flip, ∀ᶠ u in 𝓝 t, 1-gauss env flip u ∈ Complex.slitPlane := by
  have near (flip : Bool) (h : 1-gauss env flip t ∈ Complex.slitPlane) :
      ∀ᶠ u in 𝓝 t, 1-gauss env flip u ∈ Complex.slitPlane := by
    have hcont : Continuous (fun u => 1-gauss env flip u) := by
      unfold gauss
      fun_prop
    exact hcont.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds h)
  rcases complementary_slit (gauss env false t) with h | h
  · exact ⟨true, near true (by rw [opposite_argument hd]; simpa using h)⟩
  · exact ⟨false, near false h⟩

/-- Excluding integral `4p` also excludes the singular denominator
    parameters of the Gauss function. -/
theorem regular_order {p : ℂ} (h : ¬ ∃ n : ℤ, 4*p = n) : ¬ IsNonpositiveInteger (p+1) := by
  refine not_isNonpositiveInteger_iff.mpr fun j hj => ?_
  exact h ⟨4*(-(j : ℤ)-1), by push_cast; linear_combination 4*hj⟩

/-- Both choices share the same branch-safe derivative theorem. -/
theorem chart_derivative (E : HeadInterpretation ℂ) {env : String → ℂ} {flip : Bool} {t : ℂ}
    (hd : radicand env ≠ 0) (hp : ¬ ∃ n : ℤ, 4*env "p" = n)
    (hF : (P E).powDefined (powerBase env t) (env "p"))
    (hcut : 1-gauss env flip t ∈ Complex.slitPlane) :
    HasDerivAt (fun u => -(powerBase env u ^ (env "p"+1)) /
      (k env flip * (env "p"+1) * (1-gauss env flip u) ^ (env "p"+1)) *
      hypergeometric2F1 (-env "p") (env "p"+1) (env "p"+2) (gauss env flip u))
      (powerBase env t ^ env "p") t :=
  hasDerivAt_quadratic_hypergeometric2F1 (E := E) (k_ne_zero hd flip) (k_sq env flip) (regular_order hp) hF hcut
private theorem cut_eval (E : HeadInterpretation ℂ) (env : String → ℂ) (flip : Bool) (t : ℂ) :
    evalWithPowers (J E) (P E) (atPoint env t) (cut flip) = 1-gauss env flip t := by
  let K := PowerDerivativeLaws.complexWithHeads E
  cases flip <;> simp [cut, gaussArgument, q, gauss, k, radicand, evalWithPowers, K.pow_two,
    quadraticHypergeometricRoot, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
    a, b, c, x, v, z, add, sub, mul, divE, neg]
private theorem intValue_two : intValue? (2 : ℂ) = some 2 :=
  (intValue?_eq_some_iff ..).2 (by norm_num)
private theorem cut_defined (E : HeadInterpretation ℂ) {env : String → ℂ}
    (hd : radicand env ≠ 0) (flip : Bool) (t : ℂ) :
    HasValueOffCuts (J E) (P E) V ["x"] (atPoint env t) (cut flip) := by
  have hn := k_ne_zero hd flip
  let K := PowerDerivativeLaws.complexWithHeads E
  cases flip <;>
    simpa [cut, gaussArgument, q, k, radicand, evalWithPowers, K.pow_two, quadraticHypergeometricRoot,
      HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex, intValue_two,
      FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, a, b, c, x, v, z, add, sub, mul, divE, neg] using hn
private theorem read_guards (E : HeadInterpretation ℂ) (env : String → ℂ)
    (hc : ∀ cond ∈ tests, ConditionHoldsWithPrincipalValues (J E) (P E) V env cond) :
    radicand env ≠ 0 ∧ (¬∃ n : ℤ, 4*env "p" = n) ∧ env "c" ≠ 0 := by
  let K := PowerDerivativeLaws.complexWithHeads E
  refine ⟨?_, ?_, ?_⟩
  · have hne := (hc _ (by simp [tests] : discTest ∈ tests)).2.2
    have he : env "b"^2 + (-1:ℂ)*4*env "a"*env "c" = radicand env := by unfold radicand; ring
    simpa [discTest, disc, b, a, c, v, z, add, mul, powE, evalWithPowers, K.pow_two, radicand, sub_eq_add_neg] using hne
  · simpa [orderTest, p, v, z, mul, evalWithPowers, (J E).toInt?_eq]
      using (hc _ (by simp [tests] : orderTest ∈ tests)).2
  · simpa [nonzeroLead, c, v, z, evalWithPowers] using (hc _ (by simp [tests] : nonzeroLead ∈ tests)).2.2
private theorem result_eval (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex heads)
    (env : String → ℂ) (flip : Bool) (t : ℂ) :
    evalWithPowers (J E) (P E) (atPoint env t) (result flip) =
      -(powerBase env t ^ (env "p"+1)) /
      (k env flip * (env "p"+1) * (1-gauss env flip t) ^ (env "p"+1)) *
      hypergeometric2F1 (-env "p") (env "p"+1) (env "p"+2) (gauss env flip t) := by
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp [heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads]) hE
  let K := PowerDerivativeLaws.complexWithHeads E
  have headLaw (a b c u : ℂ) := H.head a b c u
  change ∀ a b c u : ℂ, E.head ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, u] = _ at headLaw
  cases flip <;>
    simp [result, cut, gaussHead, gaussArgument, q, gauss, k, radicand, quadraticExpr, orderPlusOne, evalWithPowers,
      evalArgumentsWithPowers, Expr.args, headLaw, K.pow_two, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, quadraticHypergeometricRoot,
      powerBase, a, b, c, p, x, v, z, add, sub, mul, divE, neg, powE]
private theorem result_defined (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex heads)
    {env : String → ℂ} {flip : Bool} {t : ℂ} (hd : radicand env ≠ 0)
    (hp : ¬ ∃ n : ℤ, 4*env "p" = n)
    (hQ : (P E).powDefined (powerBase env t) (env "p"))
    (hcut : 1-gauss env flip t ∈ Complex.slitPlane) :
    HasValueOffCuts (J E) (P E) V ["x"] (atPoint env t) (result flip) := by
  have H := Hypergeometric2F1DerivativeLaws.complex (by simp [heads, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.heads]) hE
  let K := PowerDerivativeLaws.complexWithHeads E
  have hp0 := regular_order hp
  have hn := k_ne_zero hd flip
  have hn1 : env "p" + 1 ≠ 0 := by simpa using not_isNonpositiveInteger_iff.mp hp0 0
  have hK := K.defined_of_eq_add_int 1 hQ (by simp : env "p"+1 = _)
  have hDom : Hypergeometric2F1Domain (fun w => 1-w ∈ Complex.slitPlane)
      (-env "p") (env "p"+1) (env "p"+2) (gauss env flip t) := .inl ⟨by ring, hp0, .inl hcut⟩
  have hInv : (1-gauss env flip t) ^ (env "p"+1) ≠ 0 :=
    fun h => Complex.slitPlane_ne_zero hcut ((Complex.cpow_eq_zero_iff _ _).mp h).1
  have headDom (a b c u : ℂ) := H.dom a b c u
  change ∀ a b c u : ℂ, E.headDefined ⟨"rubi1", "Hypergeometric2F1"⟩ [a, b, c, u] ↔ _ at headDom
  cases flip <;>
    simp [result, cut, gaussHead, gaussArgument, q, gauss, k, radicand, quadraticExpr, orderPlusOne, evalWithPowers, HasValueOffCuts,
      ArgumentsHaveValuesOffCuts, Expr.args, Expr.variesWith, Expr.varList, Expr.closed, PrincipalDomain.complex,
      evalArgumentsWithPowers, headDom, K.pow_two, intValue_two, PowerExtension.complexWithHeads,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, quadraticHypergeometricRoot,
      powerBase, a, b, c, p, x, v, z, add, sub, mul, divE, neg, powE] at hn hK hDom hcut hInv ⊢ <;>
    tauto
private theorem body_read (E : HeadInterpretation ℂ) (env : String → ℂ) (t : ℂ)
    (h : HasValueOffCuts (J E) (P E) V ["x"] (atPoint env t) parent.body) :
    (P E).powDefined (powerBase env t) (env "p") := by
  let K := PowerDerivativeLaws.complexWithHeads E
  simpa [parent, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, powerBase, HasValueOffCuts,
    Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, K.pow_two] using h

/-- Both actual rule statements use the same principal-value argument. -/
theorem chart_holds (flip : Bool) : (chart flip).HoldsForAllExponentsWithHeads heads .complex := by
  refine ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => ⟨?_, ?_, ?_⟩⟩
  · intro _ env hc t hF
    obtain ⟨hd, _, hnc⟩ := read_guards E env hc
    have hh := principal_cuts_of_varying (es := [cut flip]) env (F := parent.body) ?_ t hF
    · exact hh.mono fun _ hs => hs.mono fun _ h => hasValueOffCuts_undefinedOnBranchCutsOf h.1 h.2
    · intro s _ e he
      rw [List.mem_singleton] at he
      subst e
      refine ⟨.of_forall (cut_defined E hd flip), fun _ => -(env "c" / k env flip), .of_forall fun u => ⟨?_, ?_⟩⟩
      · simp only [cut_eval]
        have d := ((((hasDerivAt_id' u).const_mul (2 * env "c")).const_add (env "b" + k env flip)).div_const (2*k env flip)).const_sub 1
        convert d using 1
        field_simp [k_ne_zero hd flip]
      · exact neg_ne_zero.mpr (div_ne_zero hnc (k_ne_zero hd flip))
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)
  · change (chart flip).HoldsOnDomain _ _ (HasValueOffCuts _ _ V ["x"])
      (ConditionHoldsWithPrincipalValues _ _ V) (undefinedOnBranchCutsOf parent.body [cut flip])
    intro env hc t ht
    obtain ⟨hd, hp, _⟩ := read_guards E env hc
    have hl := ht.mono fun _ h => hasValueOffCuts_listed (es := [cut flip]) (by cases flip <;> decide) h
    have hQ := hl.mono fun u h => body_read E env u h.1
    have hk : ∀ᶠ u in 𝓝 t, 1 - gauss env flip u ∈ Complex.slitPlane := hl.mono fun u h => by
      have hcut : evalWithPowers (J E) (P E) (atPoint env u) (cut flip) ∈ Complex.slitPlane :=
        (h.2 _ List.mem_cons_self).2
      simpa only [cut_eval] using hcut
    refine ⟨?_, ?_⟩
    · filter_upwards [hQ, hk] with u hu hku using result_defined E hE hd hp hu hku
    · simp only [evalWithPowers_undefinedOnBranchCutsOf]
      change HasDerivAt (fun u => evalWithPowers (J E) (P E) (atPoint env u) (result flip)) _ t
      simp only [result_eval E hE]
      have K := PowerDerivativeLaws.complexWithHeads E
      simpa [parent, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, evalWithPowers,
        K.pow_two, PowerExtension.complexWithHeads, powerBase, chart] using
          chart_derivative E hd hp hQ.self_of_nhds hk.self_of_nhds

abbrev affineTest := Condition.eq c (z 0)

/-- At degree one, reduce to the affine power rather than require a
    varying Gauss argument. This includes the constant degeneration. -/
def affine : CalculusRule := { parent with
  id := parent.id ++ "AtZeroLeadingCoefficient"
  shape := .antiderivRec
  conditions := [affineTest]
  result := v "I1"
  integrals := [("I1", powE (add a (mul b x)) p)] }

theorem affine_holds : affine.HoldsForAllExponents .complex := by
  apply CalculusRule.HoldsForAllExponents.of_off_all_cuts (by decide)
  refine InterpretationLaws.complex.reductionHolds_of_linear_combination (by decide) fun env hc t ht => ?_
  have hz : env "c" = 0 := by simpa [c, v, z, exprValue] using hc.1.2.2
  simpa [affine, parent, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm, AllIntegrandsDefined,
    TermIsDefined, exprValue, Expr.closed, assignmentWithIntegrals, hz, a, b, c, p, x, v, z, add, mul, powE] using ht

/-- Restore just the two written mathematical conditions. -/
def asPrinted : CalculusRule := { parent with
  id := parent.id ++ "AsPrinted"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.1 (a+b x+c x^2)^p:19"
  conditions := [discTest, orderTest] }

/-- The old refutation uses parameters satisfying its stronger tests,
    so it also refutes the same result under the two written tests. -/
theorem printed_not_holds_complex : ¬ asPrinted.HoldsForAllExponentsWithHeads heads .complex := by
  intro h
  apply rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm_not_holds_complex
  refine ⟨h.1, fun E hE => ⟨by simp [parent, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm],
    ?_, ?_⟩⟩
  · intro env hc t hF e he
    exact False.elim (List.not_mem_nil he)
  · intro env hc t hF
    have hweak : ∀ g ∈ asPrinted.conditions, ConditionHoldsWithPrincipalValues (J E) (P E) V env g := by
      intro g hg
      simp only [asPrinted, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> exact hc _ (by simp [discTest, orderTest, disc, a, b, c, p, v, z, add, mul, powE, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm])
    exact (h.2 E hE).2.2 env hweak t hF

/-- Coverage always starts from a locally defined original source,
    and chooses one whole chart near that point. -/
theorem covers_written (E : HeadInterpretation ℂ) :
    (CoverageReading.complex E).CoversAt asPrinted [chart false, chart true, affine] := by
  intro env t h
  have hd0 : ConditionHoldsWithPrincipalValues (J E) (P E) V env discTest := h.1 _ List.mem_cons_self
  have hp0 : ConditionHoldsWithPrincipalValues (J E) (P E) V env orderTest := h.1 orderTest (by simp [asPrinted])
  by_cases hc : env "c" = 0
  · refine ⟨affine, by simp, ?_, ?_⟩
    · intro g hg
      rw [show g = affineTest from List.mem_singleton.mp hg]
      exact ⟨trivial, trivial, by simpa [affineTest, evalWithPowers] using hc⟩
    · have K := PowerDerivativeLaws.complexWithHeads E
      filter_upwards [h.2] with u hu
      simpa [CoverageReading.complex, affine, asPrinted, parent, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm,
        CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, undefinedAtZerosOf, undefinedOnBranchCutsOf, HasValueOffCuts, Expr.closed,
        Expr.variesWith, Expr.varList, evalWithPowers, K.pow_two] using hu
  · have hcs : ∀ g ∈ tests, ConditionHoldsWithPrincipalValues (J E) (P E) V env g := by
      intro g hg
      simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hd0
      · exact hp0
      · exact ⟨trivial, trivial, by simpa [nonzeroLead, evalWithPowers] using hc⟩
    obtain ⟨hd, _, _⟩ := read_guards E env hcs
    obtain ⟨flip, hflip⟩ := some_chart_near hd t
    refine ⟨chart flip, by cases flip <;> simp, hcs, ?_⟩
    filter_upwards [h.2, hflip] with u hu hk
    refine hasValueOffCuts_undefinedOnBranchCutsOf hu fun e he => ?_
    change e ∈ [cut flip] at he
    rw [List.mem_singleton] at he
    subst e
    refine ⟨cut_defined E hd flip u, ?_⟩
    change evalWithPowers (J E) (P E) (atPoint env u) (cut flip) ∈ Complex.slitPlane
    rwa [cut_eval]

/-- The written source is inhabited, using the existing nonempty positive
    discriminant chart only to witness the source, not to restrict it. -/
theorem written_covered_complex : asPrinted.CoveredByVariants heads [chart false, chart true, affine] .complex := by
  refine ⟨by simp, ?_, ?_, fun E _ => covers_written E⟩
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex heads
      hypergeometric2F1_allHeadsHaveMeaning_complex
    obtain ⟨env, hC, hF⟩ := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts_applies_complex E
    let L := PrincipalValueLaws.complexWithHeads E
    refine ⟨E, env, -3, hE, ?_, ?_⟩
    · intro g hg
      apply conditionHoldsWithPrincipalValues_of_conditionHoldsWithPowers L
      · simp only [asPrinted, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide
      · apply hC
        simp only [asPrinted, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> simp [discTest, orderTest, disc, a, b, c, p, v, z, add, mul, powE, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAwayFromBranchCuts, rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm]
    · filter_upwards [hF] with u hu
      apply hasValueOffCuts_of_definedWithPowers L _
      exact ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hu).1

end QuadraticGaussOppositeCharts
open QuadraticGaussOppositeCharts

def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart : CalculusRule :=
  { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm with
    id := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.id ++ "OnPrincipalRootChart"
    conditions := tests, result := QuadraticGaussOppositeCharts.result false
    offCutComplex := [cut false] }

def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart : CalculusRule :=
  { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm with
    id := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.id ++ "OnOppositeRootChart"
    conditions := tests, result := QuadraticGaussOppositeCharts.result true
    offCutComplex := [cut true] }

def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAtZeroLeadingCoefficient : CalculusRule :=
  { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm with
    id := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.id ++ "AtZeroLeadingCoefficient"
    shape := .antiderivRec, conditions := [affineTest]
    result := v "I1", integrals := [("I1", powE (add a (mul b x)) p)] }

def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted : CalculusRule :=
  { rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm with
    id := rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedForm.id ++ "AsPrinted"
    conditions := [discTest, orderTest] }

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted.heads : List HeadSemantics := QuadraticGaussOppositeCharts.heads

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart.heads : List HeadSemantics := QuadraticGaussOppositeCharts.heads

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart_holds_complex :
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart.heads .complex := chart_holds false

noncomputable def rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart.heads : List HeadSemantics := QuadraticGaussOppositeCharts.heads

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart_holds_complex :
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart.heads .complex := chart_holds true

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAtZeroLeadingCoefficient_holds_complex :
    rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAtZeroLeadingCoefficient.HoldsForAllExponents .complex := affine_holds

/-- The printed shifted power lies on the principal cut at a point with regular source. -/
theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted_not_holds_complex :
    ¬ rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted.HoldsForAllExponentsWithHeads rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted.heads .complex :=
  printed_not_holds_complex

theorem rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted_covered_by_variants_complex :
    CalculusRule.CoveredByVariants rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAsPrinted.heads
      [rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnPrincipalRootChart,
        rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormOnOppositeRootChart,
        rubi01_02_01_01UnreleasedRule019QuadraticPowerClosedFormAtZeroLeadingCoefficient] .complex := written_covered_complex

end OSR.Rubi

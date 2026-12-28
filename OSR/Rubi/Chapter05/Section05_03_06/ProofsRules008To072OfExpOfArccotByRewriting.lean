module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.OffCutComplex
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules001To018OfExpOfArctanAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules043To056OfExpOfArccot
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules058To071OfExpOfArccotAndPowersOfQuadraticBinomial
public import OSR.Rubi.Chapter05.Section05_03_06.StatedRules072To077AndVersion4_16Rule033WithExpOfArccotOrArccothOfLinear
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanByParts
import OSR.Toolkit.BranchCutConstants
import OSR.Toolkit.BranchCutDirect
import OSR.Toolkit.BranchCutSubstitution
import OSR.Toolkit.ConditionWeakening
import OSR.Toolkit.ConjugatePowers
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.ReductionTwoIntegrals
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Rubi section 5.3.6: `arctan(1/w)` and `arctan(w)`, with integer exponents, and corrected forms of three rules -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

set_option linter.unusedSimpArgs false

private theorem Section05_03_06.sign_mul_sign_cancel_identity {s i a b f x y : ℂ} (h : s * s = 1) (hi : i ≠ 0) (hb : b ≠ 0) :
    0 + s * x * (f * y * (s * a * i⁻¹) * (b * i⁻¹)⁻¹) = f * (x * y) * (a * b⁻¹) := by
  field_simp
  linear_combination f * x * y * a * h

private theorem Section05_03_06.mul_inv_cancel_of_product_eqs {x y z w g t f q v e : ℂ} (h : v * e = z * w) (h' : x * y = g * t) (hg : g ≠ 0) (ht : t ≠ 0) :
    0 + q * g⁻¹ * (f * t⁻¹ * (x * w) * (y * z)) = f * (q * v) * e := by
  rw [show f * (q * v) * e = f * q * (v * e) by ring, h]
  field_simp
  linear_combination f * q * z * w * h'
/-- The rational functions of `w` and of `1/w` that the exponentials are: `1 - i/w = (1 + i w)/(i w)`, and `1 + i/w = -(1 - i w)/(i w)`. -/
private theorem Section05_03_06.exp_arctan_reciprocal {w u : ℂ} (hw : w ≠ 0) 
    (a2 : 1 + -(Complex.I * w) ≠ 0) (b2 : 1 + Complex.I * w ≠ 0) (k : ℤ) :
    0 + (-1) ^ k * (u * ((1 + -(Complex.I * w)) ^ (-k) * ((1 + Complex.I * w) ^ (-k))⁻¹)) =
      u * ((1 + -(Complex.I * w⁻¹)) ^ k * ((1 + Complex.I * w⁻¹) ^ k)⁻¹) := by
  have e1 : 1 + -(Complex.I * w⁻¹) = (1 + Complex.I * w) * (Complex.I * w)⁻¹ := by
    field_simp [Complex.I_ne_zero]
    linear_combination -Complex.I_sq
  have e2 : 1 + Complex.I * w⁻¹ = -1 * (1 + -(Complex.I * w)) * (Complex.I * w)⁻¹ := by
    field_simp [Complex.I_ne_zero]
    linear_combination Complex.I_sq
  have hi := zpow_ne_zero k (mul_ne_zero Complex.I_ne_zero hw)
  have h2 := zpow_ne_zero k a2
  have h3 := zpow_ne_zero k b2
  have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_zpow]; norm_num
  have h5 : ((-1 : ℂ) ^ k) ≠ 0 := zpow_ne_zero k (by norm_num)
  rw [e1, e2, mul_zpow, mul_zpow, mul_zpow, inv_zpow, zpow_neg, zpow_neg]
  generalize (-1 : ℂ) ^ k = s at *
  field_simp
  linear_combination u * (1 + Complex.I * w) ^ k * h4

/-- Off the branch cut of the arctangent in the result. -/
theorem rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting.heads rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence ⟨rfl, rfl, by simp [rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting]⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting.heads, Heads.imaginaryUnit])
    (fun _ _ => branchCutsAreThin_arctan (by decide) (by decide)) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hc := L.allConditionsHold_of_conditions hc
  refine L.recurrence_one_at (hF.mono fun t hF => ?_)
  obtain ⟨hF, hB⟩ := hF
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF
  replace hB := (hB _ (List.mem_singleton.2 rfl)).2
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hB
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting.heads) (by simp [rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule043FunctionTimesExpOfArccotRewriting] at hc ht ⊢
  read_rule at hc ht hB ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hu, w0, hA⟩ := ht
  obtain ⟨_, k, hk⟩ := hc
  have hw : env "a" * t ≠ 0 := w0
  replace hB : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined (env "a" * t) := hB
  obtain ⟨a1, b1, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have hk' : Complex.I * (-1 * env "n") * 2⁻¹ = ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  obtain ⟨a2, b2, Y⟩ := exp_mul_arctan_eq_zpow_div_zpow E hB (-k) hk'
  have dk := L.pow.int_defined (-1) k (by norm_num)
  simp only [hk, X, Y, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hu, hB⟩, ⟨hi', .inr dk⟩, ?_⟩
  exact (Section05_03_06.exp_arctan_reciprocal hw a2 b2 k)

/-- For `b ≠ 0` the cut is thin, and for `b = 0` the constant `arctan(c a)` has a value. -/
private theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
    rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.x rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.conditions rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.body rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.offCutComplex := by
  refine branchCutsAreThin_of_implied_conditions_or_mem_slitPlane fun env hc => ?_
  by_cases hb : env "b" = 0
  · refine .inr fun t _ => ?_
    simp only [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting] at hc ⊢
    read_rule at hc ⊢
    have h1 : 1 + (env "c" * env "a") ^ 2 ∈ Complex.slitPlane := (hc.2.resolve_left fun h => h hb)
    simpa [hb] using h1
  · refine .inl ⟨[.ne (.var "b") (.int 0)], by simp [ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, hb], branchCutsAreThin_arctan_of_deriv fun env hc t ht => ?_⟩
    simp only [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting] at ht ⊢
    read_rule at hc ht ⊢
    have h1 : env "c" * (env "a" + env "b" * t) ≠ 0 := ht.2.1
    refine ⟨env "c" * env "b", ?_, mul_ne_zero (left_ne_zero_of_mul h1) hc⟩
    simpa using ((hasDerivAt_id' t).const_mul (env "b")).const_add (env "a") |>.const_mul (env "c")

/-- Off the branch cut of the arctangent in the result. -/
theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_recurrence ⟨rfl, rfl, by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting]⟩ (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting_branch_cuts_thin_complex E) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  replace hc := L.allConditionsHold_of_conditions hc
  refine L.recurrence_one_at (hF.mono fun t hF => ?_)
  obtain ⟨hF, hB⟩ := hF
  have ht := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hF
  replace hB := (hB _ (List.mem_singleton.2 rfl)).2
  rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at hB
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting] at hc ht ⊢
  read_rule at hc ht hB ⊢
  simp only [hi] at hc ⊢
  obtain ⟨hu, w0, hA⟩ := ht
  obtain ⟨⟨_, k, hk⟩, _⟩ := hc
  have hw : env "c" * (env "a" + env "b" * t) ≠ 0 := w0
  replace hB : (FieldInterpretation.complex.withHeadInterpretation E).arctanDefined (env "c" * (env "a" + env "b" * t)) := hB
  obtain ⟨a1, b1, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have hk' : Complex.I * (-1 * env "n") * 2⁻¹ = ((-k : ℤ) : ℂ) := by push_cast; rw [← hk]; ring
  obtain ⟨a2, b2, Y⟩ := exp_mul_arctan_eq_zpow_div_zpow E hB (-k) hk'
  have dk := L.pow.int_defined (-1) k (by norm_num)
  simp only [hk, X, Y, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k, 0, fun v z => by ring, hasDerivAt_const _ _, hasDerivAt_const _ _, ⟨hu, hB⟩, ⟨hi', .inr dk⟩, ?_⟩
  exact (Section05_03_06.exp_arctan_reciprocal hw a2 b2 k)

/-- `rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting` with the cut in its second condition: for `b = 0` it is not enough that `arctan(c a)` has a
value, because for `c a = 2 i` the cut that the rule leaves out is the whole plane. -/
def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut : CalculusRule := { rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting with
  id := "integration.rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut"
  legacyId := some "rubi:5 Inverse trig functions/5.3 Inverse tangent/5.3.6 Exponentials of inverse tangent:70"
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .or (.ne (.var "b") (.int 0)) (.offCutComplex (.app2 .add (.int 1) (.pow (.app2 .mul (.var "c") (.var "a")) (.int 2))))] }

/-- The heads `rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut.heads : List HeadSemantics := OSR.Heads.offCutComplex :: rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads

theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut.heads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut .complex := .of_off_all_cuts (by decide) <| by
  have h := rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting_holds_off_all_cuts
  refine .complex_of_implied_conditions (cs := rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.conditions) (fun E hE env hc => ?_)
    ⟨⟨by simpa [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewritingConstantOffCut.heads, rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads, Heads.offCutComplex, Heads.offCutComplexSymbol, Heads.imaginaryUnit] using h.1.1,
      fun g hg => (List.mem_cons.1 hg).elim (fun e => e ▸ rfl) (h.1.2 g)⟩, fun E hE => h.2 E fun g hg => hE g (List.mem_cons_of_mem _ hg)⟩
  have h1 := hc _ (List.mem_cons_self ..)
  have h2 := hc _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  refine List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2.imp_right fun h2 => ?_, by simp⟩⟩
  have h3 := (off_cut_of_offCutComplex (hE Heads.offCutComplex (List.mem_cons_self ..) _ rfl) h2).2
  simp only [evalWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two, Int.cast_one, Int.cast_ofNat] at h3
  exact ⟨⟨trivial, trivial⟩, h3⟩

/-- For `b = 0` and `c a = 2 i` the integrand and the conditions have a value, but the cut that is left out is everything. -/
theorem rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting_not_holds_complex : ¬CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting .complex := by
  intro h
  obtain ⟨E', hE'⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  let E : HeadInterpretation ℂ := { E' with fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads := hE'
  have K := (InterpretationLaws.complexWithHeads E).pow
  obtain ⟨-, hi⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads) (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting.heads]) hE
  have h0 : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (0 : ℂ) = some 0 :=
    (FieldInterpretation.toInt?_eq _ _ _).2 (by simp)
  have h2 : (2 * Complex.I) ^ 2 = -4 := by rw [mul_pow, Complex.I_sq]; norm_num
  let env : String → ℂ := fun s => if s = "a" then 2 * Complex.I else if s = "c" then 1 else 0
  have := (h.2 E hE).1 (by simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting]) env (List.forall_mem_cons.2 ⟨?_, List.forall_mem_cons.2 ⟨.inr ?_, by simp⟩⟩) 0 (.of_forall fun v => ?_)
  · obtain ⟨s, hs⟩ := this.exists
    have := hs.self_of_nhds
    simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, undefinedOnBranchCutsOf, HasValueOffCuts, evalWithPowers, env, Expr.variesWith, Expr.varList, Expr.closed,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, ArgumentsHaveValuesOffCuts] at this
    have half : ∀ n : ℤ, (2⁻¹ : ℂ) ≠ n := fun n h => by
      have h1 : (1 : ℂ) = ((2 * n : ℤ) : ℂ) := by push_cast; rw [← h]; norm_num
      have h1 : (1 : ℤ) = 2 * n := by exact_mod_cast h1
      omega
    rcases this.2 with ⟨n, hn, -⟩ | h3
    · exact half n ((FieldInterpretation.toInt?_eq _ _ _).1 hn)
    · rw [K.pow_two, h2] at h3
      rcases h3 with h3 | ⟨-, n, hn⟩
      · norm_num [Complex.slitPlane] at h3
      · exact half n hn
  all_goals
    simp [rubi05_03_06Rule072FunctionTimesExpOfArccotOfLinearRewriting, ConditionHoldsWithPrincipalValues, HasValueOffCuts, evalWithPowers, env, Expr.variesWith, Expr.varList, Expr.closed,
      CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, PrincipalDomain.complex, ArgumentsHaveValuesOffCuts, h0]
  · exact hi
  · rw [h2]; norm_num
  · refine ⟨trivial, ?_⟩
    rw [K.pow_neg_one]
    change 1 + ((2 * Complex.I)⁻¹) ^ 2 ∈ Complex.slitPlane
    rw [inv_pow, h2]
    exact .inl (by norm_num)

/-- `rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting` with `arctan` for `arctanh` in the integrand and `(-1)^(i n/2)` for `(-1)^(n/2)` in the result. -/
def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected : CalculusRule := {rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting with
  id := rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting.id ++ "Corrected"
  body := (.app2 .mul (.app2 .mul (.fn "u" (.args [(.var "x")])) (.pow (.app2 .add (.var "c") (.app2 .mul (.var "d") (.pow (.var "x") (.int (-1))))) (.var "p"))) (.app1 .exp (.app2 .mul (.var "n") (.app1 .arctan (.app2 .mul (.var "a") (.var "x"))))))
  result := (.app2 .mul (.app2 .mul (.pow (.int (-1)) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.var "c") (.var "p"))) (.var "I1"))
  conditions := [.int (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))),
    .or (.int (.var "p")) (.gt (.var "c") (.int 0)),
    .ne (.var "c") (.int 0),
    .ne (.var "a") (.int 0)]}

/-- The heads `rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- For an integer `i n/2`, wherever the arctangent in the integrand has a value. -/
theorem rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected.heads rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected.heads, Heads.imaginaryUnit], fun E hE => ?_⟩
  refine (InterpretationLaws.complexWithHeads E).one_integral_reduction_holds fun env hc t hF => ?_
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected.heads) (by simp [rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected.heads]) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (FieldInterpretation.complex.withHeadInterpretation E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  have L := InterpretationLaws.complexWithHeads E
  simp only [rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewritingCorrected, rubi05_03_06Rule008FunctionTimesBinomialPowerTimesExpOfArctanhRewriting] at hc ht ⊢
  read_rule at hc ht ⊢
  simp only [hi] at hc ⊢
  obtain ⟨⟨hu, t0, hU⟩, hA⟩ := ht
  obtain ⟨⟨_, k, hk⟩, hp, hc0, a0⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow (PowerIdentities.complexWithHeads E) (V := 1 + env "d" * (env "c" * t)⁻¹) hp hc0 (by field_simp) hU
  have hw := mul_ne_zero a0 t0
  obtain ⟨a1, b1, X⟩ := exp_mul_arctan_eq_zpow_div_zpow E hA k hk
  have dk := L.pow.int_defined (-1) k (by norm_num)
  have i0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero a0) t0
  have e1 : 1 + -1 * 1 * (Complex.I * env "a" * t)⁻¹ = -1 * (1 + -(Complex.I * (env "a" * t))) * (Complex.I * env "a" * t)⁻¹ := by
    field_simp
    ring
  have e2 : 1 + 1 * (Complex.I * env "a" * t)⁻¹ = (1 + Complex.I * (env "a" * t)) * (Complex.I * env "a" * t)⁻¹ := by
    field_simp
    ring
  have n1 : 1 + -1 * 1 * (Complex.I * env "a" * t)⁻¹ ≠ 0 := by
    rw [e1]; exact mul_ne_zero (mul_ne_zero (by norm_num) a1) (inv_ne_zero i0)
  have n2 : 1 + 1 * (Complex.I * env "a" * t)⁻¹ ≠ 0 := by rw [e2]; exact mul_ne_zero b1 (inv_ne_zero i0)
  have h3 := zpow_ne_zero k n2
  simp only [hk, X, L.pow.pow_int]
  refine ⟨fun _ => 0, fun _ => (-1) ^ k * (PowerExtension.complexWithHeads E).pow (env "c") (env "p"), 0, fun v z => by ring,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · have q1 : 1 + -(Complex.I * env "a" * t)⁻¹ ≠ 0 := by simpa [-mul_inv_rev] using n1
    have q2 : 1 + (Complex.I * env "a" * t)⁻¹ ≠ 0 := by simpa [-mul_inv_rev] using n2
    simp [-mul_inv_rev, hu, t0, hc0, d2, hi', a0, L.pow.int_defined _ _ q1, L.pow.int_defined _ _ q2, zpow_ne_zero k q2]
  · simp [hi', dk, d1]
  · have i1 := zpow_ne_zero k i0
    have b2 := zpow_ne_zero k b1
    have h4 : ((-1 : ℂ) ^ k) * (-1) ^ k = 1 := by rw [← mul_zpow]; norm_num
    rw [d3, e1, e2, mul_zpow, mul_zpow, mul_zpow, inv_zpow]
    exact Section05_03_06.sign_mul_sign_cancel_identity h4 i1 b2

/-- `rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution` with the exponents `i n/2` in the new integral, where RUBI has `n/2`. -/
def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected : CalculusRule := {rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution with
  id := rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution.id ++ "Corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  conditions := []
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]}

/-- The heads `rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected.heads rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected.heads) (by simp [rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitutionCorrected, rubi05_03_06Rule047XPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp

/-- `rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution` with the exponents `i n/2` in the new integral, where RUBI has `n/2`, and the factor `x^m (1/x)^m`, which RUBI leaves out. -/
def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected : CalculusRule := {rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution with
  id := rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution.id ++ "Corrected"
  integrals := [("I1", (.app2 .mul (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.head ⟨"nums1", "i"⟩ (.args []))) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1))))) (.pow (.app2 .mul (.pow (.var "x") (.app2 .add (.var "m") (.int 2))) (.pow (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "x")) (.pow (.var "a") (.int (-1))))) (.app2 .mul (.app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.var "n")) (.pow (.int 2) (.int (-1)))))) (.int (-1)))))]
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "x") (.var "m"))) (.pow (.app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))) (.var "m"))) (.var "I1"))
  conditions := []
  offCutComplex := [(.app2 .add (.int 1) (.pow (.pow (.app2 .mul (.var "a") (.var "x")) (.int (-1))) (.int 2)))]}

/-- The heads `rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected` uses, with their registered meanings. -/
noncomputable def rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected.heads : List HeadSemantics := [OSR.Heads.imaginaryUnit]

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected.heads rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_substitution (by decide) (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  refine L.substitution_reciprocal (n := "I1") fun env hc => ⟨1, fun t ht => ?_⟩
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected.heads) (by simp [rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitutionCorrected, rubi05_03_06Rule049XPowerTimesExpOfArccotSubstitution] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨hm, w0, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have eA : 1 + -1 * Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + -(Complex.I * (env "a" * t)⁻¹) := by rw [mul_inv]; ring
  have eB : 1 + Complex.I * t⁻¹ * (env "a")⁻¹ = 1 + Complex.I * (env "a" * t)⁻¹ := by rw [mul_inv]; ring
  have eZ : 1 + t⁻¹ ^ 2 * (env "a" ^ 2)⁻¹ = 1 + (env "a" * t)⁻¹ ^ 2 := by rw [mul_inv, mul_pow, inv_pow (env "a")]; ring
  simp only [hi, eA, eB, eZ, X, one_mul]
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := L.reciprocal_power J hm
  have m0 := L.pow_ne hm
  refine ⟨t0, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · simp [-mul_inv_rev, -inv_pow, C.left, C.right, L.pow_ne (C.left _), L.pow_ne (C.right _), a0, t0, *]
  · rw [r2]
    field_simp
  · simp [t0, *]
  · linear_combination -z * r4

/-- Off the branch cut of the arctangent, over ℂ. -/
theorem rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads, Heads.imaginaryUnit])
    (fun E _ => branchCutsAreThin_arctan_inv (c := "a") (by decide) (by decide)) fun E hE env hc t hF => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have J := PowerIdentities.complex_away_from_log_cut E
  have ht := hF.self_of_nhds
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (l := rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads) (by simp [rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting.heads]) hE
  replace hi : (complexAwayFromLogCut E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  replace hi' : (complexAwayFromLogCut E).ext.headDefined ⟨"nums1", "i"⟩ [] := hi'
  simp only [rubi05_03_06Rule067FunctionTimesBinomialPowerTimesExpOfArccotRewriting, forall_eq_or_imp, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc ht ⊢
  read_rule at hc ht ⊢
  obtain ⟨⟨⟨hu, _, hU⟩, w0, _⟩, hs⟩ := ht
  have t0 : t ≠ 0 := right_ne_zero_of_mul w0
  have a0 : env "a" ≠ 0 := left_ne_zero_of_mul w0
  obtain ⟨C, X⟩ := conjugatePowers_arctan E hs
  replace X := X (env "n") _ rfl
  have hc0 : env "c" ≠ 0 := fun h => by
    have hd : env "d" = 0 := by simpa [h, a0] using hc.1
    exact L.pow.ne_zero _ _ hU (by rw [h, hd]; ring)
  simp only [hi] at hc ⊢
  obtain ⟨hcd, hp, ⟨j, hj⟩, _, k, hk⟩ := hc
  obtain ⟨d1, d2, d3⟩ := L.pow_const_mul_eq_mul_pow J (V := 1 + (env "a" * t)⁻¹ ^ 2) hp hc0 (by rw [hcd]; field_simp) hU
  have hs' : env "p" + -1 * Complex.I * env "n" * 2⁻¹ = ((j - k : ℤ) : ℂ) := by push_cast; rw [← hj, ← hk]; ring
  have e1 := C.pow_product_mul_quotient_eq_pow_mul_pow L (p := env "p") (k := Complex.I * env "n" * 2⁻¹) (r := (k : ℂ)) (s := ((j - k : ℤ) : ℂ))
    (by rw [← hk]) (by rw [← hs']; ring)
  have i0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero a0) t0
  have eA : 1 + Complex.I * env "a" * t = Complex.I * env "a" * t * (1 + -(Complex.I * (env "a" * t)⁻¹)) := by
    field_simp
    linear_combination Complex.I_sq
  have eB : -1 + Complex.I * env "a" * t = Complex.I * env "a" * t * (1 + Complex.I * (env "a" * t)⁻¹) := by
    field_simp
    linear_combination -Complex.I_sq
  have A0 := L.pow.ne_zero _ _ (C.left 1)
  have B0 := L.pow.ne_zero _ _ (C.right 1)
  have n1 : 1 + Complex.I * env "a" * t ≠ 0 := by rw [eA]; exact mul_ne_zero i0 A0
  have n2 : -1 + Complex.I * env "a" * t ≠ 0 := by rw [eB]; exact mul_ne_zero i0 B0
  have g0 := mul_ne_zero Complex.I_ne_zero a0
  simp only [hj, hk, hs', X, L.pow.pow_int]
  have g1 := zpow_ne_zero j g0
  have g2 := zpow_ne_zero j t0
  refine ⟨fun _ => 0, fun _ => (powerAwayFromLogCut E).pow (env "c") (env "p") * ((Complex.I * env "a") ^ j)⁻¹, 0, fun v z => by ring,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_⟩
  · simp only [hu, hi', g2, L.pow.int_defined _ _ t0, L.pow.int_defined _ _ n1, L.pow.int_defined _ _ n2, true_and, or_true, not_false_eq_true,
      and_true, and_self, a0]
  · simp only [hi', d1, g1, L.pow.int_defined _ _ g0, true_and, or_true, not_false_eq_true, and_true, and_self, forall_const, implies_true]
  · rw [L.pow.pow_int, L.pow.pow_int] at e1
    rw [d3, eA, eB, mul_zpow _ _ k, mul_zpow _ _ (j - k)]
    have e3 : (Complex.I * env "a" * t) ^ (j - k) * (Complex.I * env "a" * t) ^ k = (Complex.I * env "a") ^ j * t ^ j := by
      rw [← zpow_add₀ i0, sub_add_cancel, mul_zpow]
    exact Section05_03_06.mul_inv_cancel_of_product_eqs e1 e3 g1 g2

end OSR.Rubi

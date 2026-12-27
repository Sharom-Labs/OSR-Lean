module

public import OSR.FractionalPower.InverseFunctions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter07.Section07_03_03.StatedRules005To008
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.PolyLogShifted
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.ArctanhParts
import OSR.Toolkit.BranchCutPolyLog
import OSR.Toolkit.BranchCutShapes
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.LogAbs
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.RePolyLogArctanh
import OSR.Toolkit.SubstitutionDomain

@[expose] public section
noncomputable section

/-! # Rubi section 7.3.3: `(a + b arctanh(1/(c x)))^p/(d + e x)` for `p = 2` and `p = 3` -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivative of `a + b arctanh(1/(c x))`, and the factors of `1 - c² x²`. -/
theorem Section07_03_03.hasDerivAt_arccoth_weight (ic : InverseFunctionDerivativeLaws I) {a b c t : 𝕜} (h0 : ¬c * t = 0) (h : I.fnDefined .arctanh (c * t)⁻¹) :
    HasDerivAt (fun v => a + b * I.fn .arctanh (c * v)⁻¹) (b * (c * (1 - (c * t) ^ 2)⁻¹)) t ∧ 1 + c * t ≠ 0 ∧ 1 - c * t ≠ 0 := by
  obtain ⟨h1, h2⟩ := hasDerivAt_arccoth_scale ic h0 h
  refine ⟨((h2.const_mul b).const_add a).congr_deriv (by rw [show 1 + -1 * c ^ 2 * t ^ 2 = 1 - (c * t) ^ 2 by ring]), fun h => h1 ?_,
    fun h => h1 ?_⟩
  · linear_combination (1 - c * t) * h
  · linear_combination (1 + c * t) * h

omit [CharZero 𝕜] in
theorem Section07_03_03.linearRatio_eq (c d e v : 𝕜) : 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹ = linearRatio c d e v := by
  rw [linearRatio, mul_inv_rev]

/-- The two arguments of the logarithms are on the branch cut only on a line or a circle, or never. -/
theorem Section07_03_03.frequently_linearRatio_mem_slitPlane {E : HeadInterpretation ℂ} {c d e t : ℂ} {F : ℂ → Prop} (c0 : c ≠ 0) (h3 : c * d + e ≠ 0) (hF : ∀ᶠ v in 𝓝 t, F v)
    (h1 : ∀ᶠ v in 𝓝 t, 1 + c * v ≠ 0) : ∃ᶠ s in 𝓝 t, ∀ᶠ v in 𝓝 s, F v ∧ linearRatio c d e v ∈ Complex.slitPlane := by
  by_cases h4 : c * d - e = 0
  · refine (eventually_eventually_nhds.2 ((hF.and h1).mono fun v hv => ⟨hv.1, ?_⟩)).frequently
    rw [linearRatio_degenerate h3 h4 hv.2]
    exact Complex.one_mem_slitPlane
  · have hV : HasNonzeroDerivativeNear t fun v => linearRatio c d e v :=
      ((HasNonzeroDerivativeNear.mul_inv_linear (a := d) (b := e) (c := 1) (d := c) (by intro h; exact h4 (by linear_combination -h)) h1).const_mul
        (c := 2 * c * (c * d + e)⁻¹) (by simp [c0, h3])).congr fun v => by rw [linearRatio]; ring
    exact ((HasNonzeroDerivativeNear.frequently_slitPlane hV).and_eventually (eventually_eventually_nhds.2 hF)).mono fun s hs => hs.2.and hs.1

omit [CharZero 𝕜] in
theorem Section07_03_03.one_add_neg_one_mul_eq_one_sub_linearRatio (c d e v : 𝕜) : 1 + -1 * 2 * c * (d + e * v) * ((c * d + e) * (1 + c * v))⁻¹ = 1 + -linearRatio c d e v := by
  rw [← linearRatio_eq]
  ring

omit [CharZero 𝕜] in
theorem Section07_03_03.pow_neg_one_eq_inv (L : InterpretationLaws I P) (z : 𝕜) : P.pow z (-1) = z⁻¹ := by simpa using L.pow.pow_int z (-1)

theorem Section07_03_03.pow_neg_one_defined_iff (L : InterpretationLaws I P) (z : 𝕜) :
    ((∃ n, I.toInt? (-1) = some n ∧ (n < 0 → ¬z = 0)) ∨ P.powDefined z (-1)) ↔ ¬z = 0 := by
  have h : (-1 : 𝕜) = ((-1 : ℤ) : 𝕜) := by simp
  refine ⟨?_, fun hz => .inr (by rw [h]; exact L.pow.int_defined z _ hz)⟩
  rintro (⟨n, h1, h2⟩ | h1)
  · rw [toInt?_neg_one, Option.some_inj] at h1
    exact h2 (by omega)
  · exact L.pow.ne_zero _ _ h1

/-- The two logarithms and their polylogarithms have a value at `v`. -/
def Section07_03_03.HasLogarithmAndPolyLogValuesAt (S : 𝕜 → Prop) (D : Set 𝕜) (c d e v : 𝕜) : Prop :=
  (S (2 * (1 + c * v)⁻¹) ∧ 1 + -(2 * (1 + c * v)⁻¹) ∈ D) ∧ S (linearRatio c d e v) ∧ 1 + -linearRatio c d e v ∈ D

theorem Section07_03_03.one_sub_mem_polyLogPlane_of_mem_slitPlane {z : ℂ} (h : z ∈ Complex.slitPlane) : 1 + -z ∈ Heads.polyLogPlane := by
  rcases h with h | h
  · exact .inr (by simpa using h)
  · exact .inl (by simpa using h)

theorem Section07_03_03.one_add_mul_ne_zero_of_arccoth_defined {E : HeadInterpretation ℂ} {c v : ℂ} (h0 : ¬c * v = 0) (h : (FieldInterpretation.complex.withHeadInterpretation E).fnDefined .arctanh (c * v)⁻¹) :
    1 + c * v ≠ 0 := fun h1 => by
  have h2 : 1 + (c * v)⁻¹ ≠ 0 := Complex.slitPlane_ne_zero h.1
  exact h2 (by rw [show c * v = -1 by linear_combination h1]; norm_num)

/-- At a point near which the logarithms and the polylogarithms have a value. -/
theorem rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_result_hasDerivAt_integrand (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) {S : 𝕜 → Prop} {Li : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : LogarithmAndPolyLogDerivativeLaws I.ln S Li D)
    (hd : ∀ s z, I.ext.head ⟨"rubi1", "PolyLog"⟩ [s, z] = Li s z) (hD : ∀ s z, I.ext.headDefined ⟨"rubi1", "PolyLog"⟩ [s, z] ↔ z ∈ D)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.body ∧ Section07_03_03.HasLogarithmAndPolyLogValuesAt S D (env "c") (env "d") (env "e") v) :
    ∃ (A : 𝕜 → 𝕜) (A' : 𝕜), HasDerivAt A A' t ∧ exprValue I P (Function.update env "x" t) rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.body = A' ∧
      ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.result ∧ exprValue I P (Function.update env "x" v) rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.result = A v := by
  simp only [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hd, hD, Section07_03_03.pow_neg_one_eq_inv L, Section07_03_03.pow_neg_one_defined_iff L]
  obtain ⟨k0, e0⟩ := hc
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hF.self_of_nhds
  have q0 : ¬env "c" * t = 0 := by tauto
  obtain ⟨hA, n1, n2⟩ := Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)
  refine ⟨_, _, pl.hasDerivAt_sq_over_linear I hA (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 g2 g3 g4, rfl, hF.mono fun v hv => ?_⟩
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hv
  have q0 : ¬env "c" * v = 0 := by tauto
  have n1 := (Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)).2.1
  have s1 := hS _ g1
  have s3 := hS _ g3
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  rw [Section07_03_03.one_add_neg_one_mul_eq_one_sub_linearRatio, Section07_03_03.linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.conditions rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.body
    rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.offCutComplex := by
  have key : ∀ env : String → ℂ, ∀ v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.body →
      env "c" ≠ 0 ∧ 1 + env "c" * v ≠ 0 := fun env v hv => by
    replace hv := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm] at hv
    read_rule at hv
    have q0 : ¬env "c" * v = 0 := by tauto
    exact ⟨left_ne_zero_of_mul q0, Section07_03_03.one_add_mul_ne_zero_of_arccoth_defined q0 (by tauto)⟩
  refine branchCutsAreThin_cons (branchCutsAreThin_cons branchCutsAreThin_nil fun env hc t hF => ?_) fun env hc t hF => ?_
  · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    simp only [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm] at hc
    read_rule at hc
    refine (Section07_03_03.frequently_linearRatio_mem_slitPlane (E := E) (d := env "d") (e := env "e") k.self_of_nhds.1 hc.1 (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero hc.1 hv.1.2.2
    refine ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule
    rw [Section07_03_03.linearRatio_eq]
    exact hv.2
  · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have c0 := k.self_of_nhds.1
    refine (Section07_03_03.frequently_linearRatio_mem_slitPlane (E := E) (d := 1) (e := 0) c0 (by simpa using c0) (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 := hv.1.2.2
    refine ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule
    rw [← linearRatio_one c0]
    exact hv.2

/-- Off the branch cuts of the two logarithms. -/
theorem rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.heads rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) polyLog_allHeadsHaveMeaning_complex (fun E _ => rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_branch_cuts_thin_complex E) fun E hE env hc t hF =>
    rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (((PolyLogDerivativeLaws.complex_away_from_log_cut hE).logarithmAndPolyLogDerivativeLaws (S := (· ∈ Complex.slitPlane)) (.inr (by simp))
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)) (PolyLogDerivativeLaws.complex_away_from_log_cut hE).head (PolyLogDerivativeLaws.complex_away_from_log_cut hE).dom
      (fun _ hz => hz) hc (hF.mono fun v hv => ⟨hv.1, by
        have h := hv.2
        simp only [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
        read_rule at h
        rw [Section07_03_03.linearRatio_eq] at h
        exact ⟨⟨h.1, Section07_03_03.one_sub_mem_polyLogPlane_of_mem_slitPlane h.1⟩, h.2, Section07_03_03.one_sub_mem_polyLogPlane_of_mem_slitPlane h.2⟩⟩)

/-- `rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm` over ℝ with `ln|u|` and the real part of `PolyLog[n, 1 - u]`. -/
def rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm : CalculusRule := {rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm with
  id := rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm.id ++ "RealForm"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.var "b") (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.var "b") (.int 2)) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "b")) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "b") (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1)))))}

noncomputable def rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm.heads : List HeadSemantics := [OSR.Heads.rePolyLog]

theorem rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm.heads rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm.heads, Heads.rePolyLog], fun E hE => (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_⟩
  have rl := rePolyLogHeadHasItsMeaning_of_mem (by simp [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm.heads]) hE
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  simp only [rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedFormRealForm, rubi07_03_03Rule006SquareOfLinearInArccothOverLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [rl.head, rl.dom, abs_defined_real, ln_abs_real, ln_defined_abs_real, Section07_03_03.pow_neg_one_eq_inv (InterpretationLaws.realWithHeads E), Section07_03_03.pow_neg_one_defined_iff (InterpretationLaws.realWithHeads E)]
  obtain ⟨k0, e0⟩ := hc
  have key : ∀ᶠ v in 𝓝 t, (¬env "c" * v = 0 ∧ (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * v)⁻¹) ∧ 1 + env "c" * v ≠ 0 ∧
      1 - env "c" * v ≠ 0 ∧ 2 * (1 + env "c" * v)⁻¹ ≠ 0 ∧ linearRatio (env "c") (env "d") (env "e") v ≠ 0 := hF.mono fun v hv => by
    have q0 : ¬env "c" * v = 0 := by tauto
    have hf : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * v)⁻¹ := by tauto
    have hy : ¬env "d" + env "e" * v = 0 := by tauto
    obtain ⟨-, n1, n2⟩ := Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf
    exact ⟨⟨q0, hf⟩, n1, n2, mul_ne_zero two_ne_zero (inv_ne_zero n1), mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (left_ne_zero_of_mul q0)) hy) (mul_ne_zero (inv_ne_zero n1) (inv_ne_zero k0))⟩
  have ne1 : ∀ {z : ℝ}, z ≠ 0 → 1 + -z ≠ 1 := fun h h1 => h (by linear_combination -h1)
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := key.self_of_nhds
  refine ⟨_, _, logarithmAndPolyLogDerivativeLaws_real_parts.hasDerivAt_sq_over_linear (FieldInterpretation.real.withHeadInterpretation E) (Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf).1
    (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 (ne1 g1) g3 (ne1 g3), rfl, key.mono fun v hv => ?_⟩
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := hv
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  have d1 := ne1 g1
  have d3 := ne1 g3
  rw [Section07_03_03.one_add_neg_one_mul_eq_one_sub_linearRatio, Section07_03_03.linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

/-- At a point near which the logarithms and the polylogarithms have a value. -/
theorem rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_result_hasDerivAt_integrand (L : InterpretationLaws I P) (ic : InverseFunctionDerivativeLaws I) {S : 𝕜 → Prop} {Li : 𝕜 → 𝕜 → 𝕜} {D : Set 𝕜} (pl : LogarithmAndPolyLogDerivativeLaws I.ln S Li D)
    (hd : ∀ s z, I.ext.head ⟨"rubi1", "PolyLog"⟩ [s, z] = Li s z) (hD : ∀ s z, I.ext.headDefined ⟨"rubi1", "PolyLog"⟩ [s, z] ↔ z ∈ D)
    (hS : ∀ z, S z → I.lnDefined z) {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.body ∧ Section07_03_03.HasLogarithmAndPolyLogValuesAt S D (env "c") (env "d") (env "e") v) :
    ∃ (A : 𝕜 → 𝕜) (A' : 𝕜), HasDerivAt A A' t ∧ exprValue I P (Function.update env "x" t) rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.body = A' ∧
      ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.result ∧ exprValue I P (Function.update env "x" v) rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.result = A v := by
  simp only [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [hd, hD, Section07_03_03.pow_neg_one_eq_inv L, Section07_03_03.pow_neg_one_defined_iff L]
  obtain ⟨k0, e0⟩ := hc
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hF.self_of_nhds
  have q0 : ¬env "c" * t = 0 := by tauto
  obtain ⟨hA, n1, n2⟩ := Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)
  refine ⟨_, _, pl.hasDerivAt_cube_over_linear I hA (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 g2 g3 g4, rfl, hF.mono fun v hv => ?_⟩
  obtain ⟨hB, ⟨g1, g2⟩, g3, g4⟩ := hv
  have q0 : ¬env "c" * v = 0 := by tauto
  have n1 := (Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 (by tauto)).2.1
  have s1 := hS _ g1
  have s3 := hS _ g3
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  rw [Section07_03_03.one_add_neg_one_mul_eq_one_sub_linearRatio, Section07_03_03.linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

theorem rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_branch_cuts_thin_complex (E : HeadInterpretation ℂ) : BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.conditions rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.body
    rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.offCutComplex := by
  have key : ∀ env : String → ℂ, ∀ v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.body →
      env "c" ≠ 0 ∧ 1 + env "c" * v ≠ 0 := fun env v hv => by
    replace hv := ((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    simp only [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm] at hv
    read_rule at hv
    have q0 : ¬env "c" * v = 0 := by tauto
    exact ⟨left_ne_zero_of_mul q0, Section07_03_03.one_add_mul_ne_zero_of_arccoth_defined q0 (by tauto)⟩
  refine branchCutsAreThin_cons (branchCutsAreThin_cons branchCutsAreThin_nil fun env hc t hF => ?_) fun env hc t hF => ?_
  · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have hc := (InterpretationLaws.complexWithHeads E).allConditionsHold_of_conditions hc
    simp only [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm] at hc
    read_rule at hc
    refine (Section07_03_03.frequently_linearRatio_mem_slitPlane (E := E) (d := env "d") (e := env "e") k.self_of_nhds.1 hc.1 (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero hc.1 hv.1.2.2
    refine ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule
    rw [Section07_03_03.linearRatio_eq]
    exact hv.2
  · have hF' := hF.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hv
    have k := hF'.mono fun v hv => key env v hv.1
    have c0 := k.self_of_nhds.1
    refine (Section07_03_03.frequently_linearRatio_mem_slitPlane (E := E) (d := 1) (e := 0) c0 (by simpa using c0) (hF.and k) (k.mono fun v hv => hv.2)).mono fun s hs =>
      hs.mono fun v hv => (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨hv.1.1, fun e he => ?_⟩
    obtain rfl := List.mem_singleton.1 he
    have m1 := hv.1.2.2
    refine ⟨((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 (by read_rule; exact m1), ?_⟩
    rw [((InterpretationLaws.complexWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    read_rule
    rw [← linearRatio_one c0]
    exact hv.2

/-- Off the branch cuts of the two logarithms. -/
theorem rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.heads rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_awayFromBranchCuts_antiderivative_near_point (by decide) polyLog_allHeadsHaveMeaning_complex (fun E _ => rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_branch_cuts_thin_complex E) fun E hE env hc t hF =>
    rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm_result_hasDerivAt_integrand (InterpretationLaws.complex_away_from_log_cut E) (inverseFunctionDerivativeLaws_complexAwayFromLogCut E) (((PolyLogDerivativeLaws.complex_away_from_log_cut hE).logarithmAndPolyLogDerivativeLaws (S := (· ∈ Complex.slitPlane)) (.inr (by simp))
      fun z hz => ⟨Complex.slitPlane_ne_zero hz, Complex.hasDerivAt_log hz⟩)) (PolyLogDerivativeLaws.complex_away_from_log_cut hE).head (PolyLogDerivativeLaws.complex_away_from_log_cut hE).dom
      (fun _ hz => hz) hc (hF.mono fun v hv => ⟨hv.1, by
        have h := hv.2
        simp only [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
        read_rule at h
        rw [Section07_03_03.linearRatio_eq] at h
        exact ⟨⟨h.1, Section07_03_03.one_sub_mem_polyLogPlane_of_mem_slitPlane h.1⟩, h.2, Section07_03_03.one_sub_mem_polyLogPlane_of_mem_slitPlane h.2⟩⟩)

/-- `rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm` over ℝ with `ln|u|` and the real part of `PolyLog[n, 1 - u]`. -/
def rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm : CalculusRule := {rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm with
  id := rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm.id ++ "RealForm"
  offCutComplex := []
  result := (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 3))) (.app1 .ln (.app1 .abs (.app2 .mul (.int 2) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1))))))) (.pow (.var "e") (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.int 3) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.pow (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x"))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 3)) (.app1 .ln (.app1 .abs (.app2 .mul (.app2 .mul (.app2 .mul (.int 2) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1))))))) (.pow (.var "e") (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.var "b")) (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1)))))) (.int 2))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 2), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 2))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .arctanh (.pow (.app2 .mul (.var "c") (.var "x")) (.int (-1))))))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 3), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 2) (.var "e")) (.int (-1))))) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 3)) (.pow (.var "b") (.int 3))) (.head ⟨"osr1", "re_polylog"⟩ (.args [(.int 4), (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "c")) (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x")))) (.pow (.app2 .mul (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.var "e")) (.app2 .add (.int 1) (.app2 .mul (.var "c") (.var "x")))) (.int (-1)))))]))) (.pow (.app2 .mul (.int 4) (.var "e")) (.int (-1)))))}

noncomputable def rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm.heads : List HeadSemantics := [OSR.Heads.rePolyLog]

theorem rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm.heads rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm.heads, Heads.rePolyLog], fun E hE => (InterpretationLaws.realWithHeads E).antiderivative_holds_near_point fun env hc t hF => ?_⟩
  have rl := rePolyLogHeadHasItsMeaning_of_mem (by simp [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm.heads]) hE
  have ic := InverseFunctionDerivativeLaws.real_with_heads E
  simp only [rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedFormRealForm, rubi07_03_03Rule008CubeOfLinearInArccothOverLinearClosedForm] at hc hF ⊢
  read_rule at hc hF ⊢
  simp only [rl.head, rl.dom, abs_defined_real, ln_abs_real, ln_defined_abs_real, Section07_03_03.pow_neg_one_eq_inv (InterpretationLaws.realWithHeads E), Section07_03_03.pow_neg_one_defined_iff (InterpretationLaws.realWithHeads E)]
  obtain ⟨k0, e0⟩ := hc
  have key : ∀ᶠ v in 𝓝 t, (¬env "c" * v = 0 ∧ (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * v)⁻¹) ∧ 1 + env "c" * v ≠ 0 ∧
      1 - env "c" * v ≠ 0 ∧ 2 * (1 + env "c" * v)⁻¹ ≠ 0 ∧ linearRatio (env "c") (env "d") (env "e") v ≠ 0 := hF.mono fun v hv => by
    have q0 : ¬env "c" * v = 0 := by tauto
    have hf : (FieldInterpretation.real.withHeadInterpretation E).fnDefined .arctanh (env "c" * v)⁻¹ := by tauto
    have hy : ¬env "d" + env "e" * v = 0 := by tauto
    obtain ⟨-, n1, n2⟩ := Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf
    exact ⟨⟨q0, hf⟩, n1, n2, mul_ne_zero two_ne_zero (inv_ne_zero n1), mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (left_ne_zero_of_mul q0)) hy) (mul_ne_zero (inv_ne_zero n1) (inv_ne_zero k0))⟩
  have ne1 : ∀ {z : ℝ}, z ≠ 0 → 1 + -z ≠ 1 := fun h h1 => h (by linear_combination -h1)
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := key.self_of_nhds
  refine ⟨_, _, logarithmAndPolyLogDerivativeLaws_real_parts.hasDerivAt_cube_over_linear (FieldInterpretation.real.withHeadInterpretation E) (Section07_03_03.hasDerivAt_arccoth_weight ic (a := env "a") (b := env "b") q0 hf).1
    (left_ne_zero_of_mul q0) e0 n1 n2 k0 g1 (ne1 g1) g3 (ne1 g3), rfl, key.mono fun v hv => ?_⟩
  obtain ⟨⟨q0, hf⟩, n1, n2, g1, g3⟩ := hv
  have m1 : ¬(env "c" * env "d" + env "e") * (1 + env "c" * v) = 0 := mul_ne_zero k0 n1
  have f1 : 1 + -1 * 2 * (1 + env "c" * v)⁻¹ = 1 + -(2 * (1 + env "c" * v)⁻¹) := by ring
  have two : ¬2 * env "e" = 0 := mul_ne_zero two_ne_zero e0
  have four : ¬4 * env "e" = 0 := mul_ne_zero (by norm_num) e0
  have d1 := ne1 g1
  have d3 := ne1 g3
  rw [Section07_03_03.one_add_neg_one_mul_eq_one_sub_linearRatio, Section07_03_03.linearRatio_eq, f1]
  refine ⟨by tauto, ?_⟩
  ring

end OSR.Rubi

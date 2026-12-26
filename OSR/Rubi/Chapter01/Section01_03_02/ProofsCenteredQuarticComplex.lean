module

public import OSR.HeadSemantics
public import OSR.Rubi.Chapter01.Section01_03_02.ProofsCenteredQuartic
import OSR.FractionalPower.WithExt
import OSR.Semantics
import OSR.Toolkit.BranchCuts
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegerLiterals

@[expose] public section
noncomputable section

/-! # Two logarithm charts for the centered quartic rules

The quadratic factors never vanish where the source is defined. The two
principal logarithms have complementary cuts; their derivatives agree. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

attribute [local simp] intValue_neg_one intValue_two

def centeredQuarticComplexQExpr (general positive : Bool) : Expr :=
  let D := (centeredQuarticDataExpr general).discr
  let q := Expr.app2 .div (.app2 .root (if positive then D else .app1 .neg D) (.int 2)) (.var "C")
  if positive then q else .app2 .mul (.app1 .exp (.app2 .div (.app1 .ln (.int (-1))) (.int 2))) q

def centeredQuarticComplexCut (general positive : Bool) (σ : ℤ) : Expr :=
  let p := centeredQuarticDataExpr general
  let M := Expr.app2 .mul; let A := Expr.app2 .add; let S := Expr.app2 .sub
  let y := A (.var "x") p.shift
  let U := A (M (M (.int 2) (.var "e")) (S (.pow y (.int 2)) p.k)) (M p.j y)
  let V := M (centeredQuarticComplexQExpr general positive) y
  M (.int σ) (.app2 .div (S U V) (A U V))

def centeredQuarticComplexResult (general positive : Bool) (σ : ℤ) : Expr :=
  .app2 .mul (.var "C") (.app2 .div (.app1 .ln (centeredQuarticComplexCut general positive σ))
    (centeredQuarticComplexQExpr general positive))

def centeredQuarticComplexChart (general positive : Bool) (σ : ℤ) (suffix : String) : CalculusRule :=
  let r := centeredQuarticRule general positive
  { r with id := r.id ++ suffix
           result := centeredQuarticComplexResult general positive σ
           offCutComplex := [centeredQuarticComplexCut general positive σ] }

def centeredQuarticComplexQ (general positive : Bool) (v : String → ℂ) : ℂ :=
  let D := (centeredQuarticData general v).discr
  let q := ComplexFunctions.sqrt (if positive then D else -D) / v "C"
  if positive then q else Complex.I * q

private theorem centered_i_eval : Complex.exp (Complex.log (-1) / 2) = Complex.I := by
  rw [Complex.log_neg_one, show (Real.pi : ℂ) * Complex.I / 2 = (Real.pi : ℂ) / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

private theorem centered_log_integer_exponents (general positive : Bool) (σ : ℤ) :
    hasOnlyIntegerLiteralExponents (centeredQuarticComplexCut general positive σ) = true ∧
    hasOnlyIntegerLiteralExponents (centeredQuarticComplexResult general positive σ) = true := by
  cases general <;> cases positive <;> exact ⟨rfl, rfl⟩

private theorem centered_complex_q (E : HeadInterpretation ℂ) (general positive : Bool) (v : String → ℂ)
    (hc : ∀ c ∈ (centeredQuarticRule general positive).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v c) :
    let p := centeredQuarticData general v
    let D := if positive then p.discr else -p.discr
    let q := centeredQuarticComplexQ general positive v
    v "C" ≠ 0 ∧ v "e" ≠ 0 ∧ CenteredQuarticConstraints general v ∧ D ∈ Complex.slitPlane ∧
    q ≠ 0 ∧ q ^ 2 = centeredQuarticDiscr (v "e") p.j p.l p.k := by
  obtain ⟨hC, he, _, hcs, hs⟩ := centered_quartic_read_conditions _ (PowerDerivativeLaws.complexWithHeads E) general positive v hc
  obtain ⟨_, _, hdisc⟩ := centered_quartic_normalize general v hC hcs
  let p := centeredQuarticData general v
  let D := if positive then p.discr else -p.discr
  have hD : D ∈ Complex.slitPlane := by
    apply Or.inl
    cases positive
    · have hh : p.discr.re < 0 := hs.2.2
      change 0 < (-p.discr).re
      simpa using neg_pos.mpr hh
    · exact hs.2.2
  have hND := Complex.slitPlane_ne_zero hD
  have hNS := (complex_sqrt_eq_zero _).not.mpr hND
  refine ⟨hC, he, hcs, hD, ?_, ?_⟩
  · cases positive
    · exact mul_ne_zero Complex.I_ne_zero (div_ne_zero hNS hC)
    · exact div_ne_zero hNS hC
  · dsimp only [centeredQuarticComplexQ]
    change p.discr = _ at hdisc
    cases positive <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, mul_pow, div_pow, Registry.complex_sqrt_sq, Complex.I_sq] <;>
      rw [hdisc] <;> field_simp

private theorem centered_cut_eval (E : HeadInterpretation ℂ) (general positive : Bool) (v : String → ℂ) (x : ℂ) (σ : ℤ) :
    let p := centeredQuarticData general v
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexCut general positive σ) =
    (σ : ℂ) * centeredQuarticRatio (v "e") p.j p.k (centeredQuarticComplexQ general positive v) (x + p.shift) := by
  dsimp only
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (centered_log_integer_exponents general positive σ).1).1.1]
  cases general <;> cases positive <;>
    simp [centeredQuarticComplexCut, centeredQuarticComplexQExpr, centeredQuarticComplexQ,
      centeredQuarticRatio, centeredQuarticU, centeredQuarticData, centeredQuarticDataExpr,
      eval, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, centered_i_eval, zpow_natCast]

private theorem centered_result_eval (E : HeadInterpretation ℂ) (general positive : Bool) (v : String → ℂ) (x : ℂ) (σ : ℤ) :
    let p := centeredQuarticData general v
    let q := centeredQuarticComplexQ general positive v
    evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexResult general positive σ) =
    v "C" * (Complex.log ((σ : ℂ) * centeredQuarticRatio (v "e") p.j p.k q (x + p.shift)) / q) := by
  dsimp only [centeredQuarticComplexResult, evalWithPowers]
  rw [centered_cut_eval]
  cases general <;> cases positive <;>
    simp [centeredQuarticComplexQExpr, centeredQuarticComplexQ, centeredQuarticData, centeredQuarticDataExpr,
      evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, centered_i_eval,
      PowerExtension.complexWithHeads, Complex.cpow_ofNat]

private theorem centered_cut_defined (E : HeadInterpretation ℂ) (general positive : Bool) (v : String → ℂ) (x : ℂ)
    (σ : ℤ) (hC : v "C" ≠ 0)
    (hD : (if positive then (centeredQuarticData general v).discr else -(centeredQuarticData general v).discr) ∈ Complex.slitPlane)
    (hdenom : let p := centeredQuarticData general v; let y := x + p.shift
      centeredQuarticU (v "e") p.j p.k y + centeredQuarticComplexQ general positive v * y ≠ 0) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexCut general positive σ) := by
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (centered_log_integer_exponents general positive σ).1).2.1]
  have hn : (2 : ℂ) * v "C" ≠ 0 := mul_ne_zero (by norm_num) hC
  cases general <;> cases positive <;>
    simp [centeredQuarticComplexCut, centeredQuarticComplexQExpr, centeredQuarticComplexQ,
      centeredQuarticU, centeredQuarticData, centeredQuarticDataExpr, Defined, eval,
      FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, centered_i_eval,
      zpow_natCast, hn, hC] at hD hdenom ⊢ <;>
    exact ⟨Or.inl hD, hdenom⟩

private theorem centered_result_defined (E : HeadInterpretation ℂ) (general positive : Bool) (v : String → ℂ) (x : ℂ)
    (σ : ℤ) (hC : v "C" ≠ 0)
    (hD : (if positive then (centeredQuarticData general v).discr else -(centeredQuarticData general v).discr) ∈ Complex.slitPlane)
    (hq : centeredQuarticComplexQ general positive v ≠ 0)
    (hc : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexCut general positive σ))
    (hn : evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexCut general positive σ) ≠ 0) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" x) (centeredQuarticComplexResult general positive σ) := by
  have h := evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E)
    (Function.update v "x" x) (centered_log_integer_exponents general positive σ).1
  rw [h.1.1] at hn
  rw [h.2.1] at hc
  rw [(evalWithPowers_eq_and_definedWithPowers_iff_of_hasOnlyIntegerLiteralExponents (PowerDerivativeLaws.complexWithHeads E) _
    (centered_log_integer_exponents general positive σ).2).2.1]
  have h2C : (2 : ℂ) * v "C" ≠ 0 := mul_ne_zero (by norm_num) hC
  cases general <;> cases positive <;>
    simp [centeredQuarticComplexResult, centeredQuarticComplexQExpr, centeredQuarticComplexQ,
      centeredQuarticData, centeredQuarticDataExpr, Defined, eval, FieldInterpretation.withHeadInterpretation,
      FieldInterpretation.complex, centered_i_eval, zpow_natCast, hC, h2C, hc, hn] at hD hq ⊢ <;>
    exact ⟨⟨hc, hn⟩, Or.inl hD, hq⟩


private theorem centered_complex_factors {e j l k q y : ℂ} (he : e ≠ 0)
    (hq : q ^ 2 = centeredQuarticDiscr e j l k) (hP : centeredQuartic e j l k y ≠ 0) :
    centeredQuarticU e j k y + q * y ≠ 0 ∧ centeredQuarticRatio e j k q y ≠ 0 := by
  have h := centered_quartic_factor (y := y) hq ▸ mul_ne_zero (mul_ne_zero (by norm_num) he) hP
  exact ⟨left_ne_zero_of_mul h, div_ne_zero (right_ne_zero_of_mul h) (left_ne_zero_of_mul h)⟩

private theorem centered_complex_chart (E : HeadInterpretation ℂ) (general positive : Bool) (σ : ℤ) :
    AntiderivativeHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" (centeredQuarticRule general positive).conditions
      (undefinedOnBranchCutsOf (centeredQuarticRule general positive).body [centeredQuarticComplexCut general positive σ])
      (centeredQuarticComplexResult general positive σ) := by
  intro v hc t ht
  obtain ⟨hC, he, hcs, hD, hq0, hq⟩ := centered_complex_q E general positive v hc
  obtain ⟨hn, hd, _⟩ := centered_quartic_normalize general v hC hcs
  let p := centeredQuarticData general v
  have hbody := fun x => centered_quartic_read_body _ (PowerDerivativeLaws.complexWithHeads E) general positive v x
  have hF : ∀ᶠ x in 𝓝 t, centeredQuartic (v "e") p.j p.l p.k (x + p.shift) ≠ 0 :=
    ht.mono fun x hx => hd x ▸ (hbody x).1.mp ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).1
  have hcut := ht.mono fun x hx => ((definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 hx).2 _ (List.mem_singleton_self _)
  refine ⟨hcut.mono fun x hx => centered_result_defined E general positive v x σ hC hD hq0 hx.1
    (Complex.slitPlane_ne_zero hx.2), ?_⟩
  simp only [evalWithPowers_undefinedOnBranchCutsOf, centered_result_eval, (hbody t).2, hn t, hd t]
  have hs := hcut.self_of_nhds.2
  rw [centered_cut_eval] at hs
  have d := hasDerivAt_centered_quartic_log_complex he hq0 hq hF.self_of_nhds hs
  refine ((d.comp t ((hasDerivAt_id' t).add_const p.shift)).const_mul (v "C")).congr_deriv ?_
  rw [mul_one, mul_div_assoc]

private theorem centered_numerator_eventually_ne (t u k : ℂ) :
    ∀ᶠ w in 𝓝[≠] t, (w + u) ^ 2 + k ≠ 0 := by
  by_cases ht : (t + u) ^ 2 + k = 0
  · have havoid (z : ℂ) : ∀ᶠ w in 𝓝[≠] t, w ≠ z := by
      rcases eq_or_ne t z with rfl | hn
      · exact self_mem_nhdsWithin
      · exact nhdsWithin_le_nhds (isOpen_ne.mem_nhds hn)
    filter_upwards [havoid t, havoid (-t - 2 * u)] with w hwt hwz
    rw [show (w + u) ^ 2 + k = (w - t) * (w - (-t - 2 * u)) by
      linear_combination ht]
    exact mul_ne_zero (sub_ne_zero.mpr hwt) (sub_ne_zero.mpr hwz)
  · exact nhdsWithin_le_nhds ((show ContinuousAt (fun w : ℂ => (w + u) ^ 2 + k) t from by fun_prop)
      (isOpen_ne.mem_nhds ht))

private theorem centered_complex_thin (E : HeadInterpretation ℂ) (general positive : Bool) (σ : ℤ)
    (hσ : (σ : ℂ) ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      "x" (centeredQuarticRule general positive).conditions (centeredQuarticRule general positive).body
      [centeredQuarticComplexCut general positive σ] := by
  refine branchCutsAreThin_of_frequently_nonzero_derivative fun v hc t ht e hm => ?_
  obtain rfl := List.mem_singleton.1 hm
  obtain ⟨hC, he, hcs, hD, hq0, hq⟩ := centered_complex_q E general positive v hc
  obtain ⟨_, hd, _⟩ := centered_quartic_normalize general v hC hcs
  let p := centeredQuarticData general v
  let q := centeredQuarticComplexQ general positive v
  have hF : ∀ᶠ x in 𝓝 t, centeredQuartic (v "e") p.j p.l p.k (x + p.shift) ≠ 0 :=
    ht.mono fun x hx => hd x ▸ (centered_quartic_read_body _ (PowerDerivativeLaws.complexWithHeads E) general positive v x).1.mp hx
  have hderiv (x : ℂ) (hx : centeredQuartic (v "e") p.j p.l p.k (x + p.shift) ≠ 0) :=
    (((hasDerivAt_centered_quartic_ratio he hq hx).comp x ((hasDerivAt_id' x).add_const p.shift)).const_mul (σ : ℂ))
  have hdefined := hF.mono fun x hx => centered_cut_defined E general positive v x σ hC hD
    (centered_complex_factors he hq hx).1
  have hcont : ∀ᶠ x in 𝓝 t, ContinuousAt (fun w => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) (Function.update v "x" w) (centeredQuarticComplexCut general positive σ)) x := by
    filter_upwards [hF] with x hx
    simpa only [centered_cut_eval, Function.comp_def] using (hderiv x hx).continuousAt
  refine Frequently.filter_mono ?_ (nhdsWithin_le_nhds : 𝓝[≠] t ≤ 𝓝 t)
  apply Filter.Eventually.frequently
  filter_upwards [centered_numerator_eventually_ne t p.shift p.k, nhdsWithin_le_nhds hF,
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hdefined),
    nhdsWithin_le_nhds (eventually_eventually_nhds.2 hcont)] with x hx hxF hxD hxC
  refine ⟨hxD, hxC, (σ : ℂ) * (q * (((x + p.shift) ^ 2 + p.k) /
    centeredQuartic (v "e") p.j p.l p.k (x + p.shift)) * centeredQuarticRatio (v "e") p.j p.k q (x + p.shift)), ?_, ?_⟩
  · exact mul_ne_zero hσ (mul_ne_zero (mul_ne_zero hq0 (div_ne_zero hx hxF)) (centered_complex_factors he hq hxF).2)
  · simpa only [centered_cut_eval, Function.comp_def, mul_one] using hderiv x hxF

theorem centered_complex_holds (general positive : Bool) (σ : ℤ) (suffix : String) (hσ : (σ : ℂ) ≠ 0) :
    (centeredQuarticComplexChart general positive σ suffix).HoldsForAllExponentsWithHeads [] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  have hx : (centeredQuarticRule general positive).x = "x" := by cases general <;> cases positive <;> rfl
  have hh : (centeredQuarticRule general positive).shape = .antideriv := by cases general <;> cases positive <;> rfl
  have he : (centeredQuarticRule general positive).excluded = [] := by cases general <;> cases positive <;> rfl
  simp only [centeredQuarticComplexChart, CalculusRule.HoldsOffBranchCutsWithPowers,
    CalculusRule.awayFromBranchCuts, CalculusRule.HoldsAwayFromExcludedPointsWithPowers, CalculusRule.HoldsForIntegrandWithPowers, hx, hh, he]
  exact ⟨centered_complex_thin E general positive σ hσ, centered_complex_chart E general positive σ⟩

/-- At every point where the source is defined, at least one chart is off its cut. -/
theorem centered_quartic_complex_charts_cover (E : HeadInterpretation ℂ) (general positive : Bool)
    (v : String → ℂ) (t : ℂ)
    (hc : ∀ c ∈ (centeredQuarticRule general positive).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v c)
    (hP : centeredQuarticDenom v t ≠ 0) :
    let z := fun σ => evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      (Function.update v "x" t) (centeredQuarticComplexCut general positive σ)
    z 1 ∈ Complex.slitPlane ∨ z (-1) ∈ Complex.slitPlane := by
  obtain ⟨hC, he, hcs, _, _, hq⟩ := centered_complex_q E general positive v hc
  obtain ⟨_, hd, _⟩ := centered_quartic_normalize general v hC hcs
  simp only [centered_cut_eval, Int.cast_one, Int.cast_neg, one_mul, neg_mul]
  exact Complex.mem_slitPlane_or_neg_mem_slitPlane (centered_complex_factors he hq (hd t ▸ hP)).2

theorem centered_complex_applies (E : HeadInterpretation ℂ) (general positive : Bool) (σ : ℤ)
    (hσ : σ = 1 ∨ σ = -1) :
    ∃ v : String → ℂ, ∃ t : ℂ,
      (∀ c ∈ (centeredQuarticRule general positive).conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v c) ∧
      ∀ᶠ x in 𝓝 t, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        (Function.update v "x" x) (undefinedOnBranchCutsOf (centeredQuarticRule general positive).body
          [centeredQuarticComplexCut general positive σ]) := by
  let v : String → ℂ := centeredQuarticSample general positive
  let p := centeredQuarticData general v
  let q := centeredQuarticComplexQ general positive v
  let t : ℂ := (if σ = 1 then 0 else 1) - p.shift
  have hc : ∀ c ∈ (centeredQuarticRule general positive).conditions,
      ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) v c := by
    cases general <;> cases positive <;>
      norm_num [centeredQuarticRule, rubi01_03_02Rule010QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule011QuadraticBinomialOverQuarticClosedForm, rubi01_03_02Rule012QuadraticOverQuarticClosedForm,
        rubi01_03_02Rule013QuadraticBinomialOverQuarticClosedForm, v, centeredQuarticSample, ConditionHoldsWithPowers,
        DefinedWithPowers, evalWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex,
        PowerExtension.complexWithHeads, Complex.cpow_ofNat, Complex.ofReal_sub, Complex.ofReal_div]
  obtain ⟨hC, he, hcs, hD, hq0, hq⟩ := centered_complex_q E general positive v hc
  obtain ⟨_, hd, _⟩ := centered_quartic_normalize general v hC hcs
  have hP : centeredQuartic (v "e") p.j p.l p.k (t + p.shift) ≠ 0 := by
    rcases hσ with rfl | rfl <;> cases general <;> cases positive <;>
      norm_num [t, p, v, centeredQuarticData, centeredQuarticSample, centeredQuartic]
  have hz : (σ : ℂ) * centeredQuarticRatio (v "e") p.j p.k q (t + p.shift) = 1 := by
    rcases hσ with rfl | rfl
    · cases general <;> cases positive <;>
        norm_num [t, p, v, centeredQuarticData, centeredQuarticSample, centeredQuarticRatio, centeredQuarticU]
    · have hy : t + p.shift = 1 := by norm_num [t]
      have hU : centeredQuarticU (v "e") p.j p.k 1 = 0 := by
        cases general <;> cases positive <;>
          norm_num [p, v, centeredQuarticData, centeredQuarticSample, centeredQuarticU]
      rw [hy, centeredQuarticRatio, hU]
      simp [hq0, q]
  have hd' := (((hasDerivAt_centered_quartic_ratio he hq hP).comp t
    ((hasDerivAt_id' t).add_const p.shift)).const_mul (σ : ℂ)).continuousAt
  have hcut := hd' (Complex.isOpen_slitPlane.mem_nhds (show (σ : ℂ) *
      centeredQuarticRatio (v "e") p.j p.k q (t + p.shift) ∈ Complex.slitPlane by rw [hz]; exact Or.inl (by norm_num)))
  have hnearP := (show ContinuousAt (fun x => centeredQuarticDenom v x) t by unfold centeredQuarticDenom; fun_prop)
    (isOpen_ne.mem_nhds ((hd t).symm ▸ hP))
  refine ⟨v, t, hc, ?_⟩
  filter_upwards [hcut, hnearP] with x hx hpx
  refine (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).2 ⟨
    (centered_quartic_read_body _ (PowerDerivativeLaws.complexWithHeads E) general positive v x).1.mpr hpx, ?_⟩
  simp only [List.mem_singleton, forall_eq, centered_cut_eval]
  exact ⟨centered_cut_defined E general positive v x σ hC hD (centered_complex_factors he hq (hd x ▸ hpx)).1, hx⟩

end OSR.Rubi

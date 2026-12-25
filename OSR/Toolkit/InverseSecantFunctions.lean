module

public import OSR.FractionalPower.LiteralPowers
public import OSR.HeadSemantics
public import OSR.Toolkit.BranchCuts
public import OSR.Toolkit.EllipticArc
public import OSR.Toolkit.InverseSecantSubstitution
public import OSR.Toolkit.MathlibImports
public import OSR.Toolkit.Nonconstant
public import OSR.Toolkit.OffCutThin
public import OSR.Toolkit.ReciprocalQuadratic
public import OSR.Toolkit.ReciprocalRoots
public import OSR.Toolkit.ReductionDerivative
import OSR.Toolkit.ReciprocalQuadratic
import OSR.Toolkit.ReciprocalRoots
import OSR.Toolkit.SlitRoots

@[expose] public section
noncomputable section

/-! # The inverse secant and cosecant of a function

`arccos (1/u)` and `arcsin (1/u)` for a differentiable `u` that is not constant on an interval.  Over ℝ
the points with `u² = 1` are left out: there the function need not have a derivative.  Over ℂ the points
with `u²` on the negative real axis are left out, where `√(u²)` has no value.  Neither set contains an
open set. -/

open Filter Topology
namespace OSR.Toolkit
open OSR.FractionalPower OSR.Calculus

/-- The inner function `u(x)`. -/
abbrev innerU : Expr := .fn "u" (.args [.var "x"])

/-- `f (1 / u(x))`. -/
abbrev inverseFunctionOfReciprocalU (f : UnaryOperation) : Expr := .app1 f (.pow innerU (.int (-1)))

/-- `v(x) f (1 / u(x))`. -/
abbrev vTimesInverseFunctionOfReciprocalU (f : UnaryOperation) : Expr := .app2 .mul (.fn "v" (.args [.var "x"])) (inverseFunctionOfReciprocalU f)

/-- `u` is differentiable and nowhere locally constant where `g` has a value. -/
abbrev innerFunctionConditions (g : Expr) : List Condition :=
  predicateConditionsOnFunctions [⟨"osr1", "differentiable"⟩, Heads.nonconstantSymbol] [(innerU, g)]

/-- `u² - 1`. -/
abbrev uSquaredMinusOne : Expr := .app2 .add (.pow innerU (.int 2)) (.int (-1))

/-- `u²`. -/
abbrev uSquared : Expr := .pow innerU (.int 2)

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The conditions of a statement from their simplified form. -/
theorem InterpretationLaws.conditionHoldsWithPowers_of_allConditionsHold (L : InterpretationLaws I P) {env : String → 𝕜} :
    ∀ {cs : List Condition}, AllConditionsHold I P env cs → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c
  | c :: _, h, d, hd => (List.mem_cons.1 hd).elim (fun e => e ▸ (L.conditionHoldsWithPowers_iff_conditionHolds env c).2 h.1) (L.conditionHoldsWithPowers_of_allConditionsHold h.2 d)

theorem trigonometric_inverseFunctionOfReciprocalU_facts (L : InterpretationLaws I P) {f : UnaryOperation} (ho : f = .arccos ∨ f = .arcsin) {env : String → 𝕜} {v : 𝕜}
    (h : DefinedWithPowers I P (Function.update env "x" v) (inverseFunctionOfReciprocalU f)) :
    I.ext.fnDefined "u" [v] ∧ I.ext.fn "u" [v] ≠ 0 ∧ I.fnDefined f (I.ext.fn "u" [v])⁻¹ := by
  have h2 := L.pow.ne_zero (I.ext.fn "u" [v]) (-1)
  rcases ho with rfl | rfl <;>
  · simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, L.pow.pow_neg_one] at h
    tauto

/-- `g` has a value where `F` has one, for the two forms of `g` in `innerFunctionConditions`. -/
theorem defined_trigonometric_inverseFunctionOfReciprocalU (L : InterpretationLaws I P) {f : UnaryOperation} {F : Expr} (ho : f = .arccos ∨ f = .arcsin) (hF : containsSubterm (inverseFunctionOfReciprocalU f) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedWithPowers I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (inverseFunctionOfReciprocalU f) := by
  have := trigonometric_inverseFunctionOfReciprocalU_facts L ho ((definedWithPowers_of_containsSubterm F hF).1 h)
  have h3 : I.toInt? (-1) = some (-1) := by
    simp [I.toInt?_eq]
  rcases ho with rfl | rfl <;>
    simp [Defined, DefinedArguments, eval, evalArguments, h3, this]

theorem defined_trigonometric_vTimesInverseFunctionOfReciprocalU (L : InterpretationLaws I P) {f : UnaryOperation} {F : Expr} (ho : f = .arccos ∨ f = .arcsin) (hF : containsSubterm (inverseFunctionOfReciprocalU f) F = true)
    (hv : containsSubterm (.fn "v" (.args [.var "x"])) F = true)
    (env : String → 𝕜) (v : 𝕜) (h : DefinedWithPowers I P (Function.update env "x" v) F) :
    Defined I (Function.update env "x" v) (vTimesInverseFunctionOfReciprocalU f) := by
  have h1 := defined_trigonometric_inverseFunctionOfReciprocalU L ho hF env v h
  have h2 := (definedWithPowers_of_containsSubterm F hv).1 h
  simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers] at h2
  simp only [Defined, DefinedArguments, evalArguments, eval]
  simp
  exact ⟨h2, h1⟩

/-- What the conditions say near a point where `u` and `g` have values. -/
theorem differentiableAt_and_not_eventually_const_of_conditions (K : PowerDerivativeLaws I P) (dd : DifferentiableHeadHasItsMeaning I) (dn : NonconstantHeadHasItsMeaning I) {g : Expr}
    {env : String → 𝕜} (hc : ∀ c ∈ innerFunctionConditions g, ConditionHoldsWithPowers I P env c) {t : 𝕜}
    (h1 : ∀ᶠ v in 𝓝 t, I.ext.fnDefined "u" [v])
    (h2 : ∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g)
    (hl : hasOnlyIntegerLiteralExponents g = true := by first | rfl | assumption) :
    (∀ᶠ v in 𝓝 t, DifferentiableAt 𝕜 (fun w => I.ext.fn "u" [w]) v) ∧
      ¬∀ᶠ v in 𝓝 t, I.ext.fn "u" [v] = I.ext.fn "u" [t] := by
  simp [innerFunctionConditions, predicateConditionsOnFunctions, ConditionHoldsWithPowers, evalArgumentsWithPowers, evalBodiesAsFunctions, evalBodiesAsFunctionsWithPowers_eq_of_hasOnlyIntegerLiteralExponents K, hasOnlyIntegerLiteralExponents, hl, eval, evalArguments,
    Defined, DefinedArguments, DefinedSomewhere, definedSomewhereWithPowers_iff_of_hasOnlyIntegerLiteralExponents K, dd _, dn _] at hc
  obtain ⟨⟨-, -, d⟩, -, -, n⟩ := hc
  constructor
  · filter_upwards [eventually_eventually_nhds.2 h1, eventually_eventually_nhds.2 h2] with v h1 h2
    exact d v h1 h2
  · exact Filter.not_eventually.2 (n t h1 h2)

theorem _root_.OSR.FractionalPower.InverseFunctionDerivativeLaws.hasDerivAt_arccos_reciprocal_of_ne_zero (ic : InverseFunctionDerivativeLaws I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) (hf : I.fnDefined .arccos (u t)⁻¹) (z0 : 1 - (u t)⁻¹ ^ 2 ≠ 0) :
    HasReciprocalArgumentDerivativeAt I .arccos 1 u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  have h1 := (ic.arccos_iff _).1 hf
  refine ⟨ic.root_ne_zero (ic.arcsin_root _ h1) z0, ((ic.arccos _ h1 z0).comp t (hu.fun_inv h0)).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

theorem _root_.OSR.FractionalPower.InverseFunctionDerivativeLaws.hasDerivAt_arcsin_reciprocal_of_ne_zero (ic : InverseFunctionDerivativeLaws I) {u : 𝕜 → 𝕜} {u' t : 𝕜}
    (hu : HasDerivAt u u' t) (h0 : u t ≠ 0) (hf : I.fnDefined .arcsin (u t)⁻¹) (z0 : 1 - (u t)⁻¹ ^ 2 ≠ 0) :
    HasReciprocalArgumentDerivativeAt I .arcsin (-1) u u' (I.root (1 - (u t)⁻¹ ^ 2) 2) t := by
  refine ⟨ic.root_ne_zero (ic.arcsin_root _ hf) z0, ((ic.arcsin _ hf z0).comp t (hu.fun_inv h0)).congr_deriv ?_⟩
  rw [mul_inv]
  field_simp

/-- `u / √(u²)` is locally constant. -/
theorem InterpretationLaws.hasDerivAt_div_sqrt_sq_eq_zero [CharZero 𝕜] (L : InterpretationLaws I P) {u : 𝕜 → 𝕜} {u' t : 𝕜} (hu : HasDerivAt u u' t)
    (h : SquareRootDefinedAndNonzero I (u t ^ 2)) : HasDerivAt (fun v => u v * (I.root (u v ^ 2) 2)⁻¹) 0 t := by
  have h0 : u t ≠ 0 := fun e => h.2 (by rw [e]; ring)
  have s1 : HasLogarithmicDerivativeAt u (u' * (u t)⁻¹) t := ⟨h0, hu.congr_deriv (by field_simp)⟩
  have s2 : HasLogarithmicDerivativeAt (fun v => u v ^ 2) (2 * (u' * (u t)⁻¹)) t :=
    ⟨h.2, (hu.fun_pow 2).congr_deriv (by simp; field_simp)⟩
  exact (s1.mul (s2.root L h.1).inv).hasDerivAt_zero (by field_simp; ring)
end

/-- Over ℝ, for `f = arccos` or `arcsin`, the points with `u² = 1` contain no interval. -/
theorem branchCutsAreThin_inverseFunctionOfReciprocalU_real {E : HeadInterpretation ℝ} {f : UnaryOperation} {F g : Expr} {cs : List Condition} (ho : f = .arccos ∨ f = .arcsin) (hF : containsSubterm (inverseFunctionOfReciprocalU f) F = true)
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.real.withHeadInterpretation E))
    (hf : ∀ y, (FieldInterpretation.real.withHeadInterpretation E).fnDefined f y → -1 ≤ y ∧ y ≤ 1)
    (hg : ∀ env v, DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" v) F →
      Defined (FieldInterpretation.real.withHeadInterpretation E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerFunctionConditions g, c ∈ cs)
    (hl : hasOnlyIntegerLiteralExponents g = true := by first | rfl | assumption) :
    BranchCutsAreThin (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" cs F [uSquaredMinusOne] := by
  intro env hc t ht
  have L := InterpretationLaws.realWithHeads E
  have h1 := ht.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts L ho ((definedWithPowers_of_containsSubterm F hF).1 hv)
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  have D' : ∀ᶠ v in 𝓝 t, ContinuousAt (fun w => ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [w])⁻¹) v :=
    (D.and h1).mono fun v hv => (hv.1.continuousAt).inv₀ hv.2.2.1
  have N' : ¬∀ᶠ v in 𝓝 t, ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v])⁻¹ = ((FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [t])⁻¹ :=
    fun h => N (h.mono fun v hv => inv_injective hv)
  refine ((frequently_mem_Ioo (a := -1) (b := 1) (by norm_num) D' (h1.mono fun v hv => hf _ hv.2.2) N').and_eventually
    (eventually_eventually_nhds.2 (ht.and h1))).mono fun s hs => (hs.1.and hs.2).mono fun v hv =>
      (definedWithPowers_undefinedOnBranchCutsOf_real _ _).2 ⟨hv.2.1, fun e he => ?_⟩
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨⟨h4, h5⟩, -, h6, h7, -⟩ := hv
  refine ⟨by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using h6, ?_⟩
  have h8 : 0 < (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] ^ 2 - 1 := by
    generalize (FieldInterpretation.real.withHeadInterpretation E).ext.fn "u" [v] = y at *
    have h9 : 0 < 1 - y⁻¹ ^ 2 := by nlinarith
    have h10 : 0 < y ^ 2 := by positivity
    have h11 : y ^ 2 - 1 = (1 - y⁻¹ ^ 2) * y ^ 2 := by field_simp
    rw [h11]
    exact mul_pos h9 h10
  refine h8.trans_eq ?_
  simp [evalWithPowers, evalArgumentsWithPowers, L.pow.pow_two, sub_eq_add_neg]

/-- Over ℂ the points with `u²` on the negative real axis contain no open set. -/
theorem branchCutsAreThin_inverseFunctionOfReciprocalU_complex {E : HeadInterpretation ℂ} {f : UnaryOperation} {F g : Expr} {cs : List Condition}
    (ho : f = .arccos ∨ f = .arcsin) (hF : containsSubterm (inverseFunctionOfReciprocalU f) F = true)
    (dd : DifferentiableHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E)) (dn : NonconstantHeadHasItsMeaning (FieldInterpretation.complex.withHeadInterpretation E))
    (hg : ∀ env v, DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F →
      Defined (FieldInterpretation.complex.withHeadInterpretation E) (Function.update env "x" v) g)
    (hs : ∀ c ∈ innerFunctionConditions g, c ∈ cs)
    (hl : hasOnlyIntegerLiteralExponents g = true := by first | rfl | assumption) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F [uSquared] := by
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  have L := InterpretationLaws.complexWithHeads E
  have h1 := ht.mono fun v hv => trigonometric_inverseFunctionOfReciprocalU_facts L ho ((definedWithPowers_of_containsSubterm F hF).1 hv)
  obtain ⟨D, N⟩ := differentiableAt_and_not_eventually_const_of_conditions L.pow dd dn (fun c h => hc c (hs c h)) (h1.mono fun _ h => h.1)
    (ht.mono fun v hv => hg env v hv)
  refine ⟨h1.mono fun v hv => by simpa [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers] using hv.1, ?_⟩
  obtain ⟨u', h⟩ := HasNonzeroDerivativeNear.of_not_eventually_const D N
  refine ⟨fun v => 2 * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [v] * u' v, ?_⟩
  filter_upwards [h, h1.filter_mono nhdsWithin_le_nhds] with v hv h0
  refine ⟨((hv.1.fun_pow 2).congr_deriv (by norm_num)).congr_of_eventuallyEq (.of_forall fun w => ?_),
    mul_ne_zero (mul_ne_zero two_ne_zero h0.2.1) hv.2⟩
  simp [evalWithPowers, evalArgumentsWithPowers, L.pow.pow_two]

/-- What the cut gives over ℝ. -/
theorem definedWithPowers_and_one_sub_inv_u_sq_ne_zero_real {E : HeadInterpretation ℝ} {env : String → ℝ} {F : Expr}
    (h : DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env (undefinedOnBranchCutsOf F [uSquaredMinusOne])) :
    DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env F ∧
      (E.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero (FieldInterpretation.real.withHeadInterpretation E) (E.fn "u" [env "x"] ^ 2) ∧
        1 - (E.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0) := by
  refine ((definedWithPowers_undefinedOnBranchCutsOf_real _ _).1 h).imp id fun h h0 => ⟨squareRootDefinedAndNonzero_real_iff_pos.2 (by positivity), ?_⟩
  have h1 := (h _ (List.mem_singleton_self _)).2
  simp [evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.realWithHeads E).pow.pow_two] at h1
  change 1 < |E.fn "u" [env "x"]| at h1
  generalize E.fn "u" [env "x"] = y at *
  intro h2
  have h3 : y ^ 2 = 1 := by field_simp at h2; linear_combination h2
  linarith [(one_lt_sq_iff_one_lt_abs y).2 h1]

/-- What the cut gives over ℂ. -/
theorem definedWithPowers_and_one_sub_inv_u_sq_ne_zero_complex {E : HeadInterpretation ℂ} {f : UnaryOperation} {env : String → ℂ} {F : Expr}
    (ho : f = .arccos ∨ f = .arcsin) (hF : containsSubterm (inverseFunctionOfReciprocalU f) F = true)
    (hf : ∀ y, (FieldInterpretation.complex.withHeadInterpretation E).fnDefined f y → 1 - y ^ 2 ∈ Complex.slitPlane)
    (h : DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env (undefinedOnBranchCutsOf F [uSquared])) :
    DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env F ∧
      (E.fn "u" [env "x"] ≠ 0 → SquareRootDefinedAndNonzero (FieldInterpretation.complex.withHeadInterpretation E) (E.fn "u" [env "x"] ^ 2) ∧
        1 - (E.fn "u" [env "x"])⁻¹ ^ 2 ≠ 0) := by
  obtain ⟨h1, h2⟩ := (definedWithPowers_undefinedOnBranchCutsOf_complex _ _).1 h
  refine ⟨h1, fun _ => ⟨squareRootDefinedAndNonzero_complex_iff_mem_slitPlane.2 ?_, ?_⟩⟩
  · change (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [env "x"] ^ 2 ∈ Complex.slitPlane
    simpa [evalWithPowers, evalArgumentsWithPowers, (InterpretationLaws.complexWithHeads E).pow.pow_two] using (h2 _ (List.mem_singleton_self _)).2
  · have h3 := (definedWithPowers_of_containsSubterm F hF).1 h1
    rw [← Function.update_eq_self "x" env] at h3
    exact Complex.slitPlane_ne_zero (hf _ (trigonometric_inverseFunctionOfReciprocalU_facts (InterpretationLaws.complexWithHeads E) ho h3).2.2)

end OSR.Toolkit

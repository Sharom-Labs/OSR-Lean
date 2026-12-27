module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter05.Section05_01_06.ProofsRule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction
public import OSR.Toolkit.LinearCombination
import OSR.FractionalPower.PrincipalValues.ConditionsOffCuts
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.CutResultLaws
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.EllipticRoot
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.Nonconstant
import OSR.Toolkit.OffLogLaws
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.TrigReduction

@[expose] public section
noncomputable section

/-! # Rubi section 5.1.6: `arcsin (a x² + b √(c + d x²))` and the arccosine, over ℂ

With `y = a x² + b √(c + d x²)`, `B = b² d + a² x² + 2 a b √(c + d x²)`, and `b² c = 1`:
`1 - y² = -x² B`, and `x √B/√(-x² B)` is locally constant off the branch cut of `√B`. -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction`, with the condition in the older form: the root has a value off the cut only. -/
def rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers : CalculusRule :=
  { rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction with
    conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .or (.ne (.var "a") (.int 0)) (.defined (.app2 .root (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.int 2)))] }

def rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads : List HeadSemantics := []

/-- `rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction`, with the condition in the older form: the root has a value off the cut only. -/
def rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers : CalculusRule :=
  { rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction with
    conditions := [.eq (.app2 .mul (.pow (.var "b") (.int 2)) (.var "c")) (.int 1),
    .or (.ne (.var "a") (.int 0)) (.defined (.app2 .root (.app2 .mul (.pow (.var "b") (.int 2)) (.var "d")) (.int 2)))] }

def rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads : List HeadSemantics := []

/-- `v² = k` holds at isolated points. -/
theorem Section05_01_06.eventually_sq_ne (k t : ℂ) : ∀ᶠ v in 𝓝[≠] t, v ^ 2 ≠ k := by
  by_cases h : t = 0
  · subst h
    by_cases hk : k = 0
    · subst hk
      filter_upwards [self_mem_nhdsWithin] with v hv using pow_ne_zero 2 hv
    · exact ((continuous_pow 2).continuousAt.eventually_ne (by simpa using Ne.symm hk)).filter_mono nhdsWithin_le_nhds
  · exact (hasDerivAt_pow 2 t).eventually_ne (by simpa using h)

section
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The derivatives of `√(c + d x²)`, `y`, and `B`. -/
theorem Section05_01_06.hasDerivAt_sq_add_sqrt_quadratic_and_radicand [CharZero 𝕜] (L : InterpretationLaws I P) {a b c d t : 𝕜} (h : I.rootDefined (c + d * t ^ 2) 2) (h0 : c + d * t ^ 2 ≠ 0) :
    HasDerivAt (fun v => a * v ^ 2 + b * I.root (c + d * v ^ 2) 2)
      (t * (b * d + 2 * a * I.root (c + d * t ^ 2) 2) * (I.root (c + d * t ^ 2) 2)⁻¹) t ∧
    HasDerivAt (fun v => b ^ 2 * d + a ^ 2 * v ^ 2 + 2 * a * b * I.root (c + d * v ^ 2) 2)
      (2 * a * t * (a * I.root (c + d * t ^ 2) 2 + b * d) * (I.root (c + d * t ^ 2) 2)⁻¹) t := by
  have hs : HasDerivAt (fun v : 𝕜 => v ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have h1 := (L.hasDerivAt_root_comp ((hs.const_mul d).const_add c) h h0).1
  have r0 := L.root_ne_zero h h0
  have e : (c + d * t ^ 2)⁻¹ = (I.root (c + d * t ^ 2) 2 ^ 2)⁻¹ := by rw [L.root_sq _ h]
  rw [e] at h1
  generalize I.root (c + d * t ^ 2) 2 = r at *
  refine ⟨((hs.const_mul a).fun_add (h1.const_mul b)).congr_deriv ?_,
    (((hs.const_mul (a ^ 2)).const_add (b ^ 2 * d)).fun_add (h1.const_mul (2 * a * b))).congr_deriv ?_⟩
  · field_simp
    ring
  · field_simp

/-- `x √B/√(-x² B)` is locally constant. -/
theorem Section05_01_06.hasDerivAt_mul_sqrt_div_sqrt_neg_sq_mul_zero [CharZero 𝕜] (L : InterpretationLaws I P) {B : 𝕜 → 𝕜} {B' t : 𝕜} (hB : HasDerivAt B B' t) (t0 : t ≠ 0)
    (B0 : B t ≠ 0) (h : I.rootDefined (B t) 2) (h1 : I.rootDefined (-1 * t ^ 2 * B t) 2) :
    HasDerivAt (fun v => v * I.root (B v) 2 * (I.root (-1 * v ^ 2 * B v) 2)⁻¹) 0 t := by
  have w0 : -1 * t ^ 2 * B t ≠ 0 := mul_ne_zero (mul_ne_zero (by simp) (pow_ne_zero 2 t0)) B0
  have hs : HasDerivAt (fun v : 𝕜 => -1 * v ^ 2) (-1 * (2 * t)) t := by simpa using (hasDerivAt_pow 2 t).const_mul (-1)
  have d1 := (L.hasDerivAt_root_comp hB h B0).1
  have d2 := (L.hasDerivAt_root_comp (hs.fun_mul hB) h1 w0).1
  have r1 := L.root_ne_zero h1 w0
  refine (((hasDerivAt_id' t).fun_mul d1).fun_mul (d2.fun_inv r1)).congr_deriv ?_
  generalize I.root (-1 * t ^ 2 * B t) 2 = q at *
  generalize I.root (B t) 2 = r at *
  generalize B t = β at *
  field_simp
  ring

end

/-- `B` is a negative real number only on curves. -/
theorem rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm_branch_cuts_thin_complex {E : HeadInterpretation ℂ} {cs : List Condition} {F : Expr}
    (hF : ∀ (env : String → ℂ) (v : ℂ), TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F →
      (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "c" + env "d" * v ^ 2) 2)
    (hcs : ∀ env : String → ℂ, AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env cs → env "b" ^ 2 * env "c" = 1 ∧
      (env "a" ≠ 0 ∨ (FieldInterpretation.complex.withHeadInterpretation E).rootDefined (env "b" ^ 2 * env "d") 2))
    (hy : ∀ (env : String → ℂ) (v : ℂ), TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) F →
      1 - (env "a" * v ^ 2 + env "b" * (FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * v ^ 2) 2) ^ 2 ≠ 0) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) "x" cs F [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.radicand] := by
  have L := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_hasNonzeroDerivativeNear_or_mem_slitPlane fun env hc t ht e he => ?_
  obtain rfl := List.mem_singleton.1 he
  obtain ⟨hb, ha⟩ := hcs env (L.allConditionsHold_of_conditions hc)
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hd := ht.mono fun v hv => hF env v ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
  have he : ∀ v : ℂ, evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) (Function.update env "x" v) rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.radicand =
      env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 +
        2 * env "a" * env "b" * (FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * v ^ 2) 2 := fun v => by
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
    simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.radicand, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.root]
    read_rule
  refine ⟨hd.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_, ?_⟩
  · simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.radicand, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm.root]
    read_rule
    tauto
  simp only [he]
  by_cases a0 : env "a" = 0
  · refine .inr (.of_forall fun v => ?_)
    have h := (ha.resolve_left (not_not.2 a0)).2
    have h1 := hy env t ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 ht.self_of_nhds)
    simp only [a0, zero_mul, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    refine h.resolve_right fun h0 => h1 ?_
    have d0 : env "d" = 0 := (mul_eq_zero.1 h0).resolve_left fun h => by simp [h] at hb
    have hs := L.root_sq _ hd.self_of_nhds
    simp only [d0, a0, zero_mul, zero_add, add_zero] at hs ⊢
    linear_combination -env "b" ^ 2 * hs - hb
  refine .inl ?_
  have g1 : ∀ᶠ v in 𝓝[≠] t, env "c" + env "d" * v ^ 2 ≠ 0 := by
    by_cases d0 : env "d" = 0
    · simp [d0, c0]
    · filter_upwards [Section05_01_06.eventually_sq_ne (-env "c" * (env "d")⁻¹) t] with v hv h
      exact hv (by field_simp; linear_combination h)
  have g2 : ∀ᶠ v in 𝓝[≠] t, env "d" ≠ 0 → env "a" ^ 2 * (env "c" + env "d" * v ^ 2) ≠ (env "b" * env "d") ^ 2 := by
    by_cases d0 : env "d" = 0
    · simp [d0]
    · filter_upwards [Section05_01_06.eventually_sq_ne (((env "b" * env "d") ^ 2 * (env "a" ^ 2)⁻¹ - env "c") * (env "d")⁻¹) t] with v hv _ h
      exact hv (by field_simp; linear_combination h)
  refine ⟨fun t => 2 * env "a" * t * (env "a" * (FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * t ^ 2) 2 + env "b" * env "d") *
    ((FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * t ^ 2) 2)⁻¹, ?_⟩
  filter_upwards [g1, g2, Section05_01_06.eventually_sq_ne 0 t, hd.filter_mono nhdsWithin_le_nhds] with v h1 h2 h3 h4
  refine ⟨(Section05_01_06.hasDerivAt_sq_add_sqrt_quadratic_and_radicand L h4 h1).2, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero a0) fun h => h3 (by simp [h])) fun h => ?_) (inv_ne_zero (L.root_ne_zero h4 h1))⟩
  have hr := L.root_sq _ h4
  by_cases d0 : env "d" = 0
  · exact mul_ne_zero a0 (L.root_ne_zero h4 h1) (by simpa [d0] using h)
  · refine h2 d0 ?_
    rw [← hr]
    linear_combination (env "a" * (FieldInterpretation.complex.withHeadInterpretation E).root (env "c" + env "d" * v ^ 2) 2 - env "b" * env "d") * h

/-- Off the branch cut of `√B`. -/
theorem rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads]) (fun E _ => rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm_branch_cuts_thin_complex
    (fun env v h => by simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; tauto) (fun env h => by
      simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; simp only [(PowerDerivativeLaws.complexWithHeads E).pow_two] at h; tauto)
    fun env v h => Complex.slitPlane_ne_zero (by simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; exact h.2))
    fun E _ env hc t hF => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  simp only [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, -⟩ := hc
  have ht := hF.self_of_nhds
  have hS : (complexAwayFromLogCut E).rootDefined (env "c" + env "d" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hs : HasStrictDerivAt (fun v : ℂ => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasStrictDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have S0 : env "c" + env "d" * t ^ 2 ≠ 0 := by
    intro h
    have k : env "d" * t ^ 2 ≠ 0 := fun h' => c0 (by simpa [h'] using h)
    refine (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E).ne_zero hs (fun _ => mul_ne_zero (left_ne_zero_of_mul k) (mul_ne_zero two_ne_zero fun h' => k (by simp [h'])))
      (hF.mono fun v hv => by tauto) h
  obtain ⟨hy, hB⟩ := Section05_01_06.hasDerivAt_sq_add_sqrt_quadratic_and_radicand L (a := env "a") (b := env "b") hS S0
  have hf : (complexAwayFromLogCut E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := ht.1.2
  have hg : (complexAwayFromLogCut E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := hf
  have e1 : 1 - (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 = -1 * t ^ 2 *
      (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := by
    linear_combination -env "b" ^ 2 * L.root_sq _ hS - hb
  have z0 : 1 - (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero hg
  have hr := ic.arcsin_root _ hg
  have hd := (ic.arcsin _ hf z0).comp t hy
  have w0 := z0
  rw [e1] at hr w0 hd
  have t0 : t ≠ 0 := by rintro rfl; simp at w0
  have B0 := right_ne_zero_of_mul w0
  have hBr : (complexAwayFromLogCut E).rootDefined (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) 2 := ⟨intValue?_two_complex, .inl ht.2⟩
  have hφ := Section05_01_06.hasDerivAt_mul_sqrt_div_sqrt_neg_sq_mul_zero L hB t0 B0 hBr hr
  have k1 := L.root_ne_zero hS S0
  have k2 := L.root_ne_zero hBr B0
  have k3 := L.root_ne_zero hr w0
  have k4 := mul_ne_zero k1 k2
  refine ⟨_, fun v => -1 * (v * (complexAwayFromLogCut E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * v ^ 2) 2) 2 *
      ((complexAwayFromLogCut E).root (-1 * v ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * v ^ 2) 2)) 2)⁻¹), _, fun v z => congrArg (_ + ·) (mul_assoc _ _ _).symm, (hasDerivAt_id' t).fun_mul hd, by simpa using hφ.const_mul (-1), by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (complexAwayFromLogCut E).fn .arcsin (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) = N at *
  generalize (complexAwayFromLogCut E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) 2 = r at *
  generalize (complexAwayFromLogCut E).root (-1 * t ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2)) 2 = q at *
  generalize (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2 = s at *
  field_simp
  ring

/-- Off the branch cut of `√B`. -/
theorem rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers_holds_complex : CalculusRule.HoldsOffAllCutsWithHeads rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_one_integral_near_point (n := "I1") (by decide) rfl (by simp [AllHeadsHaveMeaning, rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads]) (fun E _ => rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReductionRealForm_branch_cuts_thin_complex
    (fun env v h => by simp only [rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; tauto) (fun env h => by
      simp only [rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; simp only [(PowerDerivativeLaws.complexWithHeads E).pow_two] at h; tauto)
    fun env v h => Complex.slitPlane_ne_zero (by simp only [rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction] at h; read_rule at h; exact ((InverseFunctionDerivativeLaws.complex_with_heads E).arccos_iff _).1 h.2))
    fun E _ env hc t hF => ?_
  have L := InterpretationLaws.complex_away_from_log_cut E
  have ic := inverseFunctionDerivativeLaws_complexAwayFromLogCut E
  simp only [rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers, rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction, forall_eq, List.mem_cons, List.not_mem_nil, or_false] at hc hF ⊢
  read_rule at hc hF ⊢
  obtain ⟨hb, -⟩ := hc
  have ht := hF.self_of_nhds
  have hS : (complexAwayFromLogCut E).rootDefined (env "c" + env "d" * t ^ 2) 2 := by tauto
  have c0 : env "c" ≠ 0 := fun h => by simp [h] at hb
  have hs : HasStrictDerivAt (fun v : ℂ => env "c" + env "d" * v ^ 2) (env "d" * (2 * t)) t := by
    simpa using ((hasStrictDerivAt_pow 2 t).const_mul (env "d")).const_add (env "c")
  have S0 : env "c" + env "d" * t ^ 2 ≠ 0 := by
    intro h
    have k : env "d" * t ^ 2 ≠ 0 := fun h' => c0 (by simpa [h'] using h)
    refine (QuadraticRadicandNonzeroLaw.complex_away_from_log_cut E).ne_zero hs (fun _ => mul_ne_zero (left_ne_zero_of_mul k) (mul_ne_zero two_ne_zero fun h' => k (by simp [h'])))
      (hF.mono fun v hv => by tauto) h
  obtain ⟨hy, hB⟩ := Section05_01_06.hasDerivAt_sq_add_sqrt_quadratic_and_radicand L (a := env "a") (b := env "b") hS S0
  have hf : (complexAwayFromLogCut E).fnDefined .arccos (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := ht.1.2
  have hg : (complexAwayFromLogCut E).fnDefined .arcsin (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := (ic.arccos_iff _).1 hf
  have e1 : 1 - (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 = -1 * t ^ 2 *
      (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) := by
    linear_combination -env "b" ^ 2 * L.root_sq _ hS - hb
  have z0 : 1 - (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) ^ 2 ≠ 0 :=
    Complex.slitPlane_ne_zero hg
  have hr := ic.arcsin_root _ hg
  have hd := (ic.arccos _ hg z0).comp t hy
  have w0 := z0
  rw [e1] at hr w0 hd
  have t0 : t ≠ 0 := by rintro rfl; simp at w0
  have B0 := right_ne_zero_of_mul w0
  have hBr : (complexAwayFromLogCut E).rootDefined (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) 2 := ⟨intValue?_two_complex, .inl ht.2⟩
  have hφ := Section05_01_06.hasDerivAt_mul_sqrt_div_sqrt_neg_sq_mul_zero L hB t0 B0 hBr hr
  have k1 := L.root_ne_zero hS S0
  have k2 := L.root_ne_zero hBr B0
  have k3 := L.root_ne_zero hr w0
  have k4 := mul_ne_zero k1 k2
  refine ⟨_, fun v => v * (complexAwayFromLogCut E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * v ^ 2) 2) 2 *
      ((complexAwayFromLogCut E).root (-1 * v ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * v ^ 2 + 2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * v ^ 2) 2)) 2)⁻¹, _, fun v z => rfl, (hasDerivAt_id' t).fun_mul hd, hφ, by tauto, by tauto, ?_⟩
  beta_reduce
  generalize (complexAwayFromLogCut E).fn .arccos (env "a" * t ^ 2 + env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) = N at *
  generalize (complexAwayFromLogCut E).root (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2) 2 = r at *
  generalize (complexAwayFromLogCut E).root (-1 * t ^ 2 * (env "b" ^ 2 * env "d" + env "a" ^ 2 * t ^ 2 +
      2 * env "a" * env "b" * (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2)) 2 = q at *
  generalize (complexAwayFromLogCut E).root (env "c" + env "d" * t ^ 2) 2 = s at *
  field_simp
  ring

theorem rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction_holds_complex :
    rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.conditions) (by decide) (by simp [rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads])
    rubi05_01_06Rule036ArcsinOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers_holds_complex

theorem rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction_holds_complex :
    rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.HoldsForAllExponentsWithHeads rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.heads .complex := .of_off_all_cuts (by decide) <|
  holdsOffAllCutsWithHeads_of_constants_off_cut (cs := rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.conditions) (by decide) (by simp [rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers.heads])
    rubi05_01_06Rule037ArccosOfSumOfXPowerAndSqrtQuadraticBinomialReduction.withDefinedPowers_holds_complex

end OSR.Rubi

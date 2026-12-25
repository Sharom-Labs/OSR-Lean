module

public import OSR.FractionalPower.Semantics
public import OSR.Rewrite
public import OSR.SymDeriv
public import OSR.Toolkit.Statements
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.RealCounterexample
import OSR.IntegrationFindings
import OSR.Toolkit.RubiProvenance
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.ExpressionAbbreviations

@[expose] public section
noncomputable section

/-! Lemmas used by several chapters: domains, derivatives, changes of variable, and integrand rewrites. -/

set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

namespace OSR.CalculusAudit

section
open Filter Set Complex
open scoped Topology Real

/-- On the negative real axis, the limit from below has imaginary part −π
while the value of the principal logarithm has imaginary part π. -/
theorem not_continuousAt_log_of_neg_real {z : ℂ} (hre : z.re < 0) (him : z.im = 0) :
    ¬ ContinuousAt Complex.log z := by
  intro hc
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] z) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simpa only [Set.mem_ofPred_eq, him] using (le_refl (0 : ℝ)))
  have below := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
    hre him
  have point : Tendsto Complex.log (𝓝[s] z) (𝓝 (Complex.log z)) :=
    hc.continuousWithinAt.tendsto
  have eq := congrArg Complex.im (tendsto_nhds_unique point below)
  simp [Complex.log_im, Complex.arg_eq_pi_iff.mpr ⟨hre, him⟩] at eq
  linarith [Real.pi_pos]

/-- The published interpretation's guard holds throughout a neighbourhood of
the witness. The proposed derivative value is defined there and fails at -1. -/
theorem exists_ne_zero_not_hasDerivAt_log :
    ∃ t : ℂ, (∀ᶠ z in 𝓝 t, z ≠ 0) ∧ t ≠ 0 ∧ ¬ HasDerivAt Complex.log (1 / t) t := by
  refine ⟨-1, ?_, by simp, fun hd => not_continuousAt_log_of_neg_real (by simp) (by simp) hd.continuousAt⟩
  exact isOpen_ne.mem_nhds (by simp)

end

end OSR.CalculusAudit

namespace OSR.RealDerivatives

section
open Filter Topology Set

theorem hasStrictDerivAt_coth {x : ℝ} (hx : Real.sinh x ≠ 0) :
    HasStrictDerivAt RealFunctions.coth (-1 / Real.sinh x ^ 2) x := by
  have heq : RealFunctions.coth = fun y => Real.cosh y / Real.sinh y := by
    funext y
    simp [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh, div_eq_mul_inv, mul_comm]
  rw [heq]
  refine ((Real.hasStrictDerivAt_cosh x).div (Real.hasStrictDerivAt_sinh x) hx).congr_deriv ?_
  have h := Real.cosh_sq_sub_sinh_sq x
  field_simp
  linarith [sq (Real.sinh x), sq (Real.cosh x)]

end

end OSR.RealDerivatives

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem not_holds_complex_across_log_cut (r : CalculusRule) (hr : r.shape = .antiderivRec) (env : String → ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ z in 𝓝 (-1:ℂ), Defined FieldInterpretation.complex (Function.update env r.x z) r.body)
    (bad : ∀ k : String → ℂ, ¬ ContinuousAt (fun z =>
      eval FieldInterpretation.complex (assignmentWithIntegralValues env (r.integrals.map Prod.fst) (fun h z => (z+1)*k h) r.x z) r.result) (-1)) :
    ¬ r.Holds .complex := by
  intro valid
  let k (h : String) := ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x (-1)))).getD 0
  let Φ (h : String) (z : ℂ) := (z+1)*k h
  have slopes : ∀ i ∈ r.integrals, HasDerivAt (Φ i.1)
      (eval FieldInterpretation.complex (Function.update env r.x (-1)) i.2) (-1) := by
    intro i hi
    have hk : k i.1 = eval FieldInterpretation.complex (Function.update env r.x (-1)) i.2 := by simp [k,lookup i hi]
    have h := ((hasDerivAt_id' (-1:ℂ)).add_const 1).mul_const (k i.1)
    simpa only [one_mul,hk,Φ] using h
  simp only [CalculusRule.Holds,hr] at valid
  exact bad k (((valid env guards _ source).2 Φ slopes).2.continuousAt)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open Filter Topology
variable {K : Type*} [NontriviallyNormedField K]

theorem hasDerivAt_zpow_succ {u : K → K} {u' t : K} (hu : HasDerivAt u u' t) (j : ℤ)
    (defined : j < 0 → u t ≠ 0) :
    HasDerivAt (fun z => u z ^ (j+1)) (((j:K)+1)*u t^j*u') t := by
  have domain : u t ≠ 0 ∨ 0≤j+1 := by
    by_cases h : j<0
    · exact Or.inl (defined h)
    · exact Or.inr (by omega)
  apply ((hasDerivAt_zpow (j+1) (u t) domain).comp t hu).congr_deriv
  rw [add_sub_cancel_right]
  push_cast
  rfl

end

end OSR.Toolkit

namespace OSR.SourceComplex

section
open OSR OSR.Calculus Filter Topology

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_of_antiderivRec_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivRec) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.complex (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_reductionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.complex (Function.update env r.x t) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_of_antiderivSubst_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivSubst) (env : String → ℂ) (t : ℂ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.complex env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.complex (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.complex (assignmentWithSubstitutedIntegralValues FieldInterpretation.complex env (r.integrals.map Prod.fst) r.substs Φ r.x t) r.result) :
    ¬ r.Holds .complex := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.complex (Function.update env r.x (substitutedValueAt FieldInterpretation.complex env r.substs r.x h t)))).getD 0
  let Φ (h : String) (w : ℂ) := w * slope h
  apply not_substitutionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.complex (Function.update env r.x (substitutedValueAt FieldInterpretation.complex env r.substs r.x i.1 t)) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' (substitutedValueAt FieldInterpretation.complex env r.substs r.x i.1 t)).mul_const (slope i.1)

end

end OSR.SourceComplex

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_two_integral_values_const_mul (C1 C2 t : 𝕜) :
    HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I1") C1 t ∧
      HasDerivAt ((fun h w => if h = "I1" then w * C1 else w * C2) "I2") C2 t :=
  ⟨by simpa using hasDerivAt_mul_const C1, by simpa using hasDerivAt_mul_const C2⟩

end

section
open OSR OSR.Calculus Filter Topology

/-- A continuous expression of `w` and `log w` that takes different values on
the two sides of the cut is discontinuous at `-1`. -/
theorem not_continuousAt_comp_log_of_jump (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I))) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w)) (-1) := by
  intro hc
  have : (𝓝[{z : ℂ | z.im < 0}] (-1 : ℂ)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (by rw [Complex.closure_setOfPred_im_lt]; simp)
  have hlim : Tendsto Complex.log (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-(Real.pi * Complex.I))) := by
    have h := Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero (z := -1)
      (by norm_num) (by norm_num)
    simpa [sub_eq_add_neg] using h
  have hid : Tendsto (fun w : ℂ => w) (𝓝[{z : ℂ | z.im < 0}] (-1)) (𝓝 (-1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h1 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (-(Real.pi * Complex.I)))) := hΨ.tendsto.comp (hid.prodMk_nhds hlim)
  have h2 : Tendsto (fun w => Ψ w (Complex.log w)) (𝓝[{z : ℂ | z.im < 0}] (-1))
      (𝓝 (Ψ (-1) (Real.pi * Complex.I))) := by
    have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {z : ℂ | z.im < 0}))
    simpa [Complex.log_neg_one] using this
  exact hne (tendsto_nhds_unique h2 h1)

/-- A recursive rule is refuted by a point near which the integrand is defined
and a choice of antiderivatives for which the result is not continuous there. -/
theorem not_reductionHolds_of_result_not_continuousAt {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
    {x : String} {cs : List Condition} {F G : Expr} {ints : List (String × Expr)}
    (env : String → 𝕜) (t : 𝕜) (hc : ∀ c ∈ cs, c.Holds I env)
    (hF : ∀ᶠ v in 𝓝 t, Defined I (Function.update env x v) F) (Φ : String → 𝕜 → 𝕜)
    (hΦ : ∀ i ∈ ints, HasDerivAt (Φ i.1) (eval I (Function.update env x t) i.2) t)
    (hnc : ¬ ContinuousAt (fun v => eval I (assignmentWithIntegralValues env (ints.map (·.1)) Φ x v) G) t) :
    ¬ ReductionHolds I x cs F G ints :=
  fun h => hnc (((h env hc t hF).2 Φ hΦ).2.continuousAt)

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- `x^(n p) (b + a x^(-n))^p = (a + b x^n)^p` for `x ≠ 0`. -/
theorem zpow_mul_add_mul_zpow_neg_zpow (w a b : 𝕜) (n p : ℤ) (hw : w ≠ 0) :
    w ^ (n * p) * (b + a * w ^ (-n)) ^ p = (a + b * w ^ n) ^ p := by
  have hn : w ^ n ≠ 0 := zpow_ne_zero n hw
  have h1 : b + a * w ^ (-n) = (a + b * w ^ n) * (w ^ n)⁻¹ := by
    rw [zpow_neg]; field_simp; ring
  have hz : w ^ (n * p) ≠ 0 := zpow_ne_zero _ hw
  rw [h1, mul_zpow, inv_zpow, ← zpow_mul]
  field_simp

end

section
open OSR OSR.Calculus Filter Topology

/-- `d/dw log(c wⁿ) = n/t` where `c tⁿ > 0` (at `t = 0` this forces `n = 0`). -/
theorem hasDerivAt_log_monomial (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    HasDerivAt (fun w => Real.log (c * w ^ n)) ((n : ℝ) / t) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    subst hn
    simpa using hasDerivAt_const (0 : ℝ) (Real.log c)
  · have hc : c ≠ 0 := by rintro rfl; simp at h
    have := ((hasDerivAt_zpow n t (Or.inl ht)).const_mul c).log h.ne'
    convert this using 1
    rw [zpow_sub_one₀ ht]
    field_simp

/-- `t (n/t) = n` where `c tⁿ > 0`. -/
theorem mul_intCast_div_self_of_monomial_pos (c t : ℝ) (n : ℤ) (h : 0 < c * t ^ n) :
    t * ((n : ℝ) / t) = n := by
  rcases eq_or_ne t 0 with rfl | ht
  · have hn : n = 0 := by
      by_contra hn
      rw [zero_zpow n hn, mul_zero] at h
      exact lt_irrefl 0 h
    simp [hn]
  · field_simp

theorem eq_intCast_of_intValue_eq_some {v : ℝ} {k : ℤ} (h : intValue? v = some k) : v = (k : ℝ) :=
  (intValue?_eq_some_iff _ _).1 h

end

section
open OSR OSR.Calculus

theorem real_exp_intCast_mul (k:ℤ) (w:ℝ) : Real.exp ((k:ℝ)*w) = Real.exp w ^ k := by
  apply Complex.ofReal_injective
  push_cast
  rw [Complex.exp_int_mul]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

/-- Recover the recursive rule from a direct derivative for its explicit summand. -/
theorem reduction_holds_real_of_hasDerivAt {cs : List Condition} (F E H K : Expr)
    (hEI : "I1" ∉ E.varList) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (hobl : ∀ env : String → ℝ, (∀ k ∈ cs, k.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      Defined FieldInterpretation.real env K ∧
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) E ∧
        Defined FieldInterpretation.real (Function.update env "x" v) H) ∧
      HasDerivAt (fun w => eval FieldInterpretation.real (Function.update env "x" w) E)
        (eval FieldInterpretation.real (Function.update env "x" t) F -
          eval FieldInterpretation.real env K * eval FieldInterpretation.real (Function.update env "x" t) H) t) :
    ReductionHolds FieldInterpretation.real "x" cs F (.app2 .add E (.app2 .mul K (.var "I1"))) [("I1", H)] := by
  intro env hcs t hF
  obtain ⟨hK, hd, hD⟩ := hobl env hcs t hF
  have hfree : ∀ h ∈ ["I1"], h ∉ K.varList := by simpa using hKI
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd.mono fun _ h => h.2
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    refine ⟨?_, ?_⟩
    · filter_upwards [hd] with v hv
      simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).2,
        (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).2, hK, hv.1, true_and]
    · have hfun : (fun v => eval FieldInterpretation.real (assignmentWithIntegralValues env (([("I1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .add E (.app2 .mul K (.var "I1")))) =
          fun v => eval FieldInterpretation.real (Function.update env "x" v) E + eval FieldInterpretation.real env K * Φ "I1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_of_not_mem_single_integral hEI env Φ v).1,
          (eval_assignmentWithIntegralValues_const hKx hfree env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun]
      exact (hD.add (hΦ.const_mul _)).congr_deriv (by ring)

def leftSummandOrSelf : Expr → Expr
  | .app2 .add E _ => E
  | E => E

def leftFactorOfRightSummandOrOne : Expr → Expr
  | .app2 .add _ (.app2 .mul K _) => K
  | _ => .int 1

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem substitution_holds_with_constant_factor {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {cs : List Condition}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "I1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "I1")) [("I1", H)] [("I1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "I1" := fun e => hKI (e ▸ hn)
    simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substitutedValueAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substitutedValueAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1",g)] Φ "x" w) (.app2 .mul K (.var "I1"))) =
          fun w => eval I env K * Φ "I1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt]
      change HasDerivAt (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["I1"] [("I1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _

def leftFactorOrSelf : Expr → Expr
  | .app2 .mul k _ => k
  | e => e

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR

def leftSummandOrSelfOfSum : Expr → Expr
  | .app2 .add a _ => a
  | e => e

def leftFactorOfLastSummandOrOne : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | _ => .int 1

/-- Successive integer powers at every base, including zero. The only
exception at zero occurs in the transition from exponent -1 to 0. -/
theorem zpow_succ_eq_zpow_mul_self {K : Type*} [Field K] (x : K) (k : ℤ)
    (ok : x ≠ 0 ∨ k + 1 ≠ 0) : x^(k+1) = x^k*x := by
  by_cases hx : x = 0
  · subst x
    simp [zero_zpow _ (ok.resolve_left (by simp))]
  · exact zpow_add_one₀ hx k

theorem cast_succ_mul_zpow_succ {K : Type*} [Field K] (x : K) (k : ℤ) :
    ((k+1:ℤ):K)*x^(k+1) = ((k+1:ℤ):K)*(x^k*x) := by
  by_cases hk : k+1 = 0
  · simp [hk]
  · rw [zpow_succ_eq_zpow_mul_self x k (Or.inr hk)]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.SymbolicDerivative

theorem zpow_add_int {K : Type*} [Field K] (x : K) (k : ℤ) (j : ℕ)
    (h : x ≠ 0 ∨ 0 ≤ k) : x^(k+(j:ℤ)) = x^k*x^j := by
  rcases h with h | h
  · rw [zpow_add₀ h, zpow_natCast]
  · lift k to ℕ using h
    rw [← Nat.cast_add, zpow_natCast, zpow_natCast, pow_add]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- An integer-valued function continuous at `t` is constant near `t`, in a field whose
nonzero integers have norm at least one. -/
theorem eventually_eq_of_eventually_int_of_norm (hint : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : 𝕜)‖) {g : 𝕜 → 𝕜} {t : 𝕜}
    (hg : ContinuousAt g t) (hI : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, g w = n) : ∀ᶠ w in 𝓝 t, g w = g t := by
  obtain ⟨n0, hn0⟩ := hI.self_of_nhds
  have hc : ∀ᶠ w in 𝓝 t, ‖g w - g t‖ < 1 := by
    filter_upwards [hg (Metric.ball_mem_nhds (g t) one_pos)] with w hw
    simpa [dist_eq_norm] using hw
  filter_upwards [hI, hc] with w hw hwc
  obtain ⟨n, hn⟩ := hw
  rw [hn, hn0] at hwc ⊢
  by_contra hne
  have h1 : n - n0 ≠ 0 := sub_ne_zero.2 (fun h => hne (by rw [h]))
  have h2 := hint _ h1
  push_cast at h2
  linarith

/-- A function constant near `t` has derivative zero there. -/
theorem deriv_eq_zero_of_eventually_eq {g : 𝕜 → 𝕜} {g' t : 𝕜} (hd : HasDerivAt g g' t)
    (he : ∀ᶠ w in 𝓝 t, g w = g t) : g' = 0 :=
  hd.unique ((hasDerivAt_const t (g t)).congr_of_eventuallyEq he)

theorem toInt_one (I : FieldInterpretation ℝ) : I.toInt? (1 : ℝ) = some (1) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_three (I : FieldInterpretation ℝ) : I.toInt? (3 : ℝ) = some (3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_four (I : FieldInterpretation ℝ) : I.toInt? (4 : ℝ) = some (4) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_two (I : FieldInterpretation ℝ) : I.toInt? (-2 : ℝ) = some (-2) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_three (I : FieldInterpretation ℝ) : I.toInt? (-3 : ℝ) = some (-3) :=
  (I.toInt?_eq _ _).2 (by simp)

theorem toInt_neg_four (I : FieldInterpretation ℝ) : I.toInt? (-4 : ℝ) = some (-4) :=
  (I.toInt?_eq _ _).2 (by simp)

end

section
open OSR OSR.Calculus Filter Topology

/-- `n (x · x^(n-1)) = n xⁿ` for every integer `n` and every `x`. -/
theorem int_mul_zpow_pred (x : ℝ) (k : ℤ) : (k : ℝ) * (x * x ^ (k - 1)) = k * x ^ k := by
  rcases eq_or_ne k 0 with hk | hk
  · simp [hk]
  rcases eq_or_ne x 0 with hx | hx
  · simp [hx, zero_zpow k hk]
  · rw [mul_comm x, ← zpow_add_one₀ hx, sub_add_cancel]

/-- `d/dw tanh (a + b w) = b / cosh² (a + b w)`. -/
theorem hasDerivAt_tanh_linear (a b t : ℝ) :
    HasDerivAt (fun w => Real.tanh (a + b * w)) (b / Real.cosh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have hc : Real.cosh (a + b * t) ≠ 0 := (Real.cosh_pos _).ne'
  have h := ((Real.hasDerivAt_sinh (a + b * t)).div (Real.hasDerivAt_cosh (a + b * t)) hc).comp t hl
  have hf : (fun w => Real.tanh (a + b * w)) = (fun w => Real.sinh (a + b * w) / Real.cosh (a + b * w)) := by
    funext w; rw [Real.tanh_eq_sinh_div_cosh]
  rw [hf]
  refine h.congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination b * hcs

/-- `d/dw coth (a + b w) = -b / sinh² (a + b w)` where `sinh (a + b w) ≠ 0`. -/
theorem hasDerivAt_coth_linear (a b t : ℝ) (hs : Real.sinh (a + b * t) ≠ 0) :
    HasDerivAt (fun w => RealFunctions.coth (a + b * w)) (-b / Real.sinh (a + b * t) ^ 2) t := by
  have hl : HasDerivAt (fun w => a + b * w) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  have h := ((Real.hasDerivAt_cosh (a + b * t)).div (Real.hasDerivAt_sinh (a + b * t)) hs).comp t hl
  have hev : (fun w => Real.cosh (a + b * w) / Real.sinh (a + b * w)) =ᶠ[𝓝 t] (fun w => RealFunctions.coth (a + b * w)) := by
    have hcont : ContinuousAt (fun w => Real.sinh (a + b * w)) t := by fun_prop
    filter_upwards [hcont.eventually_ne hs] with w hw
    have hc : Real.cosh (a + b * w) ≠ 0 := (Real.cosh_pos _).ne'
    simp only [RealFunctions.coth, Real.tanh_eq_sinh_div_cosh]
    field_simp
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hcs := Real.cosh_sq_sub_sinh_sq (a + b * t)
  field_simp
  linear_combination -b * hcs

/-- An affine function that takes integer values on a neighbourhood is constant. -/
theorem slope_eq_zero_of_eventually_intValue {a b c t : ℝ}
    (h : ∀ᶠ w in 𝓝 t, ∃ k : ℤ, intValue? (c * (a + b * w)) = some k) : c * b = 0 := by
  by_contra hcb
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h
  have hpos : 0 < |c * b| := abs_pos.2 hcb
  set δ := min (ε / 2) (1 / (2 * |c * b|)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hδc : |c * b| * δ ≤ 1 / 2 := by
    have := min_le_right (ε / 2) (1 / (2 * |c * b|))
    calc |c * b| * δ ≤ |c * b| * (1 / (2 * |c * b|)) := by gcongr
      _ = 1 / 2 := by field_simp
  obtain ⟨k1, hk1⟩ := hb (y := t) (by simp [hε])
  obtain ⟨k2, hk2⟩ := hb (y := t + δ) (by
    rw [Real.dist_eq, show t + δ - t = δ by ring, abs_of_pos hδpos]; exact hδε)
  rw [intValue?_eq_some_iff] at hk1 hk2
  have hdiff : ((k2 - k1 : ℤ) : ℝ) = c * b * δ := by push_cast; rw [← hk1, ← hk2]; ring
  have habs : |((k2 - k1 : ℤ) : ℝ)| < 1 := by
    rw [hdiff, abs_mul, abs_of_pos hδpos]; linarith
  have hk : k2 - k1 = 0 := by
    have : |k2 - k1| < 1 := by exact_mod_cast habs
    exact Int.abs_lt_one_iff.1 this
  rw [hk] at hdiff
  push_cast at hdiff
  have : c * b * δ ≠ 0 := mul_ne_zero hcb hδpos.ne'
  exact this hdiff.symm

/-- The discontinuity survives the addition of a continuous function. -/
theorem not_continuousAt_comp_log_add_of_jump (Ψ : ℂ → ℂ → ℂ)
    (hΨ : ContinuousAt (fun p : ℂ × ℂ => Ψ p.1 p.2) (-1, -(Real.pi * Complex.I)))
    (hne : Ψ (-1) (Real.pi * Complex.I) ≠ Ψ (-1) (-(Real.pi * Complex.I)))
    (g : ℂ → ℂ) (hg : ContinuousAt g (-1)) :
    ¬ ContinuousAt (fun w => Ψ w (Complex.log w) + g w) (-1) := by
  intro h
  apply not_continuousAt_comp_log_of_jump Ψ hΨ hne
  convert h.sub hg using 1
  funext w
  simp

theorem intValue_neg_intCast (k : ℤ) : intValue? (-(k:ℝ)) = some (-k) :=
  (intValue?_eq_some_iff _ _).2 (by norm_num)

theorem tanh_one_ne_zero : Real.tanh 1 ≠ 0 := by
  rw [Real.tanh_eq_sinh_div_cosh]
  positivity

theorem coth_one_ne_zero : RealFunctions.coth 1 ≠ 0 := by simp [RealFunctions.coth,tanh_one_ne_zero]

theorem sin_arctan_half_ne_zero : Real.sin (Real.arctan (1/2)) ≠ 0 := by
  rw [Real.sin_arctan]
  positivity

end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_artanh_of_mem {x : ℝ} (hl : -1 < x) (hr : x < 1) :
    HasDerivAt Real.artanh (1 - x ^ 2)⁻¹ x := by
  have heq : (fun y => 1 / 2 * Real.log ((1 + y) / (1 - y))) =ᶠ[𝓝 x] Real.artanh := by
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    rw [Real.artanh_eq_half_log ⟨hy.1.le, hy.2.le⟩]
  have hp : 0 < 1 + x := by linarith
  have hq : 0 < 1 - x := by linarith
  have hd := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) hq.ne'
  have hlog := (Real.hasDerivAt_log (div_pos hp hq).ne').comp x hd
  refine (((hlog.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq heq.symm).congr_deriv ?_)
  have hn : 1 - x ^ 2 ≠ 0 := by nlinarith
  simp only [id_eq]
  field_simp [hp.ne', hq.ne', hn]
  ring

end

section
open OSR OSR.Calculus Filter Topology

theorem eq_zero_and_eq_zero_of_sq_add_sq {a b : ℝ} (h : a^2+b^2=0) : a=0 ∧ b=0 :=
  ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩

end

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

def EqualValuesWhereDefined (l r:Expr) : Prop := Defined I E l → Defined I E r ∧ eval I E l = eval I E r

theorem equalValuesWhereDefined_powerExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (powerExpression l v) (powerExpression r v) := by
  rintro ⟨hl,hd,k,hk,nz⟩
  obtain ⟨hr,eq⟩ := h hl
  refine ⟨⟨hr,hd,k,hk,eq ▸ nz⟩,?_⟩
  simp [eval,hk,eq]

theorem equalValuesWhereDefined_productExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (productExpression v l) (productExpression v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v * ·) eq⟩

theorem equalValuesWhereDefined_sumExpression {l r:Expr} (v:Expr) (h:EqualValuesWhereDefined I E l r) : EqualValuesWhereDefined I E (sumExpression v l) (sumExpression v r) := by
  rintro ⟨hv,hl⟩
  obtain ⟨hr,eq⟩ := h hl
  exact ⟨⟨hv,hr⟩,congrArg (eval I E v + ·) eq⟩

theorem rewriting_holds_of_equal_values {F H:Expr} {cs:List Condition}
    (point: ∀ (env:String→K), (∀ g ∈ cs, g.Holds I env) → ∀ w, EqualValuesWhereDefined I (Function.update env "x" w) F H) :
    ReductionHolds I "x" cs F (.var "I1") [("I1",H)] := by
  intro env guards t source
  constructor
  · intro j hj; simp only [List.mem_singleton] at hj; subst j
    filter_upwards [source] with w hw using (point env guards w hw).1
  · intro Φ slopes
    refine ⟨Eventually.of_forall (fun _ => trivial),?_⟩
    rw [(point env guards t source.self_of_nhds).2]
    simpa [eval,assignmentWithIntegralValues] using slopes ("I1",H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]


abbrev aTimesFirstPlusBTimesSecondIntegral := sumExpression (productExpression (.var "a") (.var "I1")) (productExpression (.var "b") (.var "I2"))

theorem reductionHolds_of_eval_eq_linear_combination (I : FieldInterpretation K) (F H J : Expr)
    (point : ∀ env : String → K, Defined I env F → Defined I env H ∧ Defined I env J ∧
      eval I env F = env "a" * eval I env H + env "b" * eval I env J) :
    ReductionHolds I "x" [] F aTimesFirstPlusBTimesSecondIntegral [("I1",H),("I2",J)] := by
  intro env _ t source
  refine ⟨?_,fun Φ slopes => ⟨?_,?_⟩⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl | rfl
    · exact source.mono fun _ h => (point _ h).1
    · exact source.mono fun _ h => (point _ h).2.1
  · exact Eventually.of_forall fun _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩
  · have s := slopes ("I1",H) (by simp)
    have u := slopes ("I2",J) (by simp)
    rw [(point _ source.self_of_nhds).2.2]
    simp [eval,assignmentWithIntegralValues]
    exact (s.const_mul (env "a")).add (u.const_mul (env "b"))

theorem mul_linear_expansion_holds (I : FieldInterpretation K) (W U : Expr) :
    ReductionHolds I "x" [] (productExpression W (aPlusBTimesExpression U)) aTimesFirstPlusBTimesSecondIntegral [("I1",W),("I2",productExpression W U)] := by
  apply reductionHolds_of_eval_eq_linear_combination
  intro env h
  refine ⟨h.1, ⟨h.1,h.2.2.2⟩,?_⟩
  simp only [eval]
  ring

theorem mul_linear_mul_expansion_holds (I : FieldInterpretation K) (W U D : Expr) :
    ReductionHolds I "x" [] (productExpression (productExpression W (aPlusBTimesExpression U)) D) aTimesFirstPlusBTimesSecondIntegral
      [("I1",productExpression W D),("I2",productExpression (productExpression W U) D)] := by
  apply reductionHolds_of_eval_eq_linear_combination
  intro env h
  refine ⟨⟨h.1.1,h.2⟩,⟨⟨h.1.1,h.1.2.2.2⟩,h.2⟩,?_⟩
  simp only [eval]
  ring

end

section
open OSR OSR.Calculus Filter Topology

/-- A positive integer with an integer reciprocal equals one. -/
theorem eq_one_of_int_of_inv_int {v : ℝ} {a b : ℤ} (ha : intValue? v = some a)
    (hb : intValue? v⁻¹ = some b) (pos : 0 < v⁻¹) : v=1 := by
  have ea := (intValue?_eq_some_iff _ _).1 ha
  have eb := (intValue?_eq_some_iff _ _).1 hb
  have nz : v ≠ 0 := ne_of_gt (inv_pos.mp pos)
  have one : a*b = 1 := by
    exact_mod_cast (show (a:ℝ)*(b:ℝ) = 1 by rw [←ea, ←eb, mul_inv_cancel₀ nz])
  have ap : 0 < a := by exact_mod_cast (show (0:ℝ)<a by rw [←ea];exact inv_pos.mp pos)
  have bp : 0 < b := by exact_mod_cast (show (0:ℝ)<b by rwa [←eb])
  have a1 : a = 1 := by nlinarith [Int.mul_nonneg (show 0≤a-1 by omega) (show 0≤b-1 by omega)]
  simpa [a1] using ea

end

section
open Filter Topology

/-- Differentiate the two residuals of the square-root reduction without dividing by the scale. -/
theorem hasDerivAt_sqrt_mul_power_by_parts (R P Φ Ψ : ℝ→ℝ) (D L k n B t:ℝ)
    (hr:R t≠0) (sq:(R t)^2=1+L*t^2)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (s1:HasDerivAt Φ (t*B) t) (s2:HasDerivAt Ψ (P t/R t) t) :
    HasDerivAt (fun z=> z*(D*R z)*P z/2-(k*n/2*D)*Φ z+(1/2*D)*Ψ z)
      (D*R t*P t) t := by
  have h := ((((hasDerivAt_id' t).mul (r.const_mul D)).mul p).div_const 2).sub (s1.const_mul (k*n/2*D))
  apply (h.add (s2.const_mul (1/2*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr]
  linear_combination -(D*P t)*sq

theorem sqrt_quadratic_eq_sqrt_mul_sqrt_one_add (d L e : ℝ) (hd:0≤d) (ee:e=d*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt d*Real.sqrt (1+L*z^2) := by
  rw [←Real.sqrt_mul hd,ee]
  congr 1
  ring

theorem hasDerivAt_sqrt_one_add_mul_sq (L t:ℝ) (pos:0<1+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (1+L*z^2)) (L*t/Real.sqrt (1+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add 1).sqrt pos.ne').congr_deriv
  ring

theorem sqrt_quadratic_eq_sqrt_mul_sqrt (C d D L e :ℝ) (hD:0≤D) (q:d=D*C) (ee:e=D*L) (z:ℝ) :
    Real.sqrt (d+e*z^2)=Real.sqrt D*Real.sqrt (C+L*z^2) := by
  rw [←Real.sqrt_mul hD,q,ee];congr 1;ring

theorem hasDerivAt_sqrt_const_add_mul_sq (C L t:ℝ) (pos:0<C+L*t^2) :
    HasDerivAt (fun z=>Real.sqrt (C+L*z^2)) (L*t/Real.sqrt (C+L*t^2)) t := by
  apply ((((hasDerivAt_pow 2 t).const_mul L).const_add C).sqrt pos.ne').congr_deriv
  ring

/-- Differentiate the weighted square-root recursion; M1 encodes the raised monomial. -/
theorem hasDerivAt_monomial_mul_sqrt_mul_power_recurrence (R P M1 Φ Ψ : ℝ→ℝ) (D L k n B f m W t:ℝ)
    (hr:R t≠0) (hf:f≠0) (hm:m+1≠0)
    (r:HasDerivAt R (L*t/R t) t) (p:HasDerivAt P (k*n*B/R t) t)
    (w:HasDerivAt M1 ((m+1)*W*f) t)
    (s1:HasDerivAt Φ (M1 t*B) t) (s2:HasDerivAt Ψ ((M1 t*(f*t))*P t/R t) t) :
    HasDerivAt (fun z=> M1 z*(D*R z)*P z/(f*(m+1))-
      (k*n/(f*(m+1))*D)*Φ z-(L/(f^2*(m+1))*D)*Ψ z) (W*(D*R t)*P t) t := by
  have E := (((w.mul (r.const_mul D)).mul p).div_const (f*(m+1))).sub (s1.const_mul (k*n/(f*(m+1))*D))
  apply (E.sub (s2.const_mul (L/(f^2*(m+1))*D))).congr_deriv
  simp only [Pi.mul_apply]
  field_simp [hr,hf,hm]
  ring

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

lemma int_lt_of_interpretation_lt (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) {j k : ℤ}
    (h : I.lt (j : 𝕜) (k : 𝕜)) : j < k := by
  have hh := (hlt j k).mp (by simpa using h)
  exact_mod_cast hh

lemma zpow_pred_mul_self (t : 𝕜) (k : ℤ) (hk : k ≠ 0) (ht : k < 0 → t ≠ 0) :
    t ^ (k + -1) * t = t ^ k := by
  by_cases h : t = 0
  · subst t; simp [zero_zpow _ hk]
  · simpa using (zpow_add_one₀ h (k + -1)).symm

lemma intCast_mul_zpow_pred_mul_self (t : 𝕜) (k : ℤ) (ht : k < 0 → t ≠ 0) :
    (k : 𝕜) * t ^ (k + -1) * t = k * t ^ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [mul_assoc, zpow_pred_mul_self t k hk ht]

end

section
open OSR OSR.Calculus Filter Topology

theorem holds_of_pointwise_integrand {𝕜 : Type} [NontriviallyNormedField 𝕜] (I : FieldInterpretation 𝕜)
    {F H : Expr} {cs : List Condition}
    (pointwise : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ w,
      Defined I (Function.update env "x" w) F →
      Defined I (Function.update env "x" w) H ∧
        eval I (Function.update env "x" w) F = eval I (Function.update env "x" w) H) :
    ReductionHolds I "x" cs F (.var "osrIntegral1") [("osrIntegral1", H)] := by
  intro env guards t source
  refine ⟨?_, fun Φ slopes => ?_⟩
  · intro i hi
    simp only [List.mem_singleton] at hi
    subst i
    exact source.mono fun w hw => (pointwise env guards w hw).1
  · refine ⟨Eventually.of_forall fun _ => trivial, ?_⟩
    rw [(pointwise env guards t source.self_of_nhds).2]
    simpa [eval, assignmentWithIntegralValues] using slopes ("osrIntegral1", H) (by simp)

end

section
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem eval_assignmentWithIntegralValues_of_constant {K : Expr} {holes : List String} (hKx : "x" ∉ K.varList)
    (hK : ∀ h ∈ holes, h ∉ K.varList) (env : String → 𝕜) (Φ : String → 𝕜 → 𝕜) (v : 𝕜) :
    eval I (assignmentWithIntegralValues env holes Φ "x" v) K = eval I env K ∧
      (Defined I (assignmentWithIntegralValues env holes Φ "x" v) K ↔ Defined I env K) := by
  have h' : ∀ n ∈ K.varList, assignmentWithIntegralValues env holes Φ "x" v n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun h => hKx (h ▸ hn)
    have hh : n ∉ holes := fun h => hK n h hn
    simp [assignmentWithIntegralValues, Function.update, hx, hh]
  exact ⟨Calculus.eval_congr I K h', Calculus.defined_congr I K h'⟩

/-- **Two residual integrals** `K₁ I₁ + K₂ I₂`: the integrand is pointwise
`K₁ H₁ + K₂ H₂`. -/
theorem two_integral_expansion_holds_with_definedness {cs : List Condition} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₁) ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H₂) ∧
      eval I (Function.update env "x" t) F =
        eval I env K₁ * eval I (Function.update env "x" t) H₁ +
          eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1", H₁), ("osrIntegral2", H₂)] := by
  intro env hcs t hF
  obtain ⟨hk₁, hk₂, hd₁, hd₂, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact hd₁
    · exact hd₂
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H₁) t := hΦ ("osrIntegral1", H₁) (by simp)
    have hΦ₂ : HasDerivAt (Φ "osrIntegral2") (eval I (Function.update env "x" t) H₂) t := hΦ ("osrIntegral2", H₂) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined,
        (eval_assignmentWithIntegralValues_of_constant hK₁.1 hK₁.2 env Φ v).2, (eval_assignmentWithIntegralValues_of_constant hK₂.1 hK₂.2 env Φ v).2,
        hk₁, hk₂, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env
          (([("osrIntegral1", H₁), ("osrIntegral2", H₂)] : List (String × Expr)).map (·.1)) Φ "x" v)
          (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))) =
          fun v => eval I env K₁ * Φ "osrIntegral1" v + eval I env K₂ * Φ "osrIntegral2" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval,
          (eval_assignmentWithIntegralValues_of_constant hK₁.1 hK₁.2 env Φ v).1, (eval_assignmentWithIntegralValues_of_constant hK₂.1 hK₂.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact (hΦ₁.const_mul _).add (hΦ₂.const_mul _)

def leftFactorOfFirstSummand : Expr → Expr
  | .app2 .add (.app2 .mul k _) _ => k
  | e => e

def leftFactorOfSecondSummand : Expr → Expr
  | .app2 .add _ (.app2 .mul k _) => k
  | e => e

theorem two_integral_expansion_holds_of_pointwise_eq {cs : List Condition} (F H₁ H₂ K₁ K₂ : Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1", "osrIntegral2"], h ∉ K₂.varList)
    (h : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t,
      Defined I (Function.update env "x" t) F →
      Defined I env K₁ ∧ Defined I env K₂ ∧
      Defined I (Function.update env "x" t) H₁ ∧ Defined I (Function.update env "x" t) H₂ ∧
      eval I (Function.update env "x" t) F = eval I env K₁ * eval I (Function.update env "x" t) H₁ +
        eval I env K₂ * eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  apply two_integral_expansion_holds_with_definedness F H₁ H₂ K₁ K₂ hK₁ hK₂
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

end

section
open OSR OSR.Calculus Filter Topology

/-- Choose a linear function through each residual's required slope at the witness point. -/
theorem not_holds_real_of_antiderivRec_result_undefined (r : CalculusRule) (shape : r.shape = .antiderivRec) (env : String → ℝ) (t : ℝ)
    (lookup : ∀ i ∈ r.integrals, r.integrals.lookup i.1 = some i.2)
    (guards : ∀ c ∈ r.conditions, c.Holds FieldInterpretation.real env)
    (source : ∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env r.x w) r.body)
    (bad : ∀ Φ, ¬ Defined FieldInterpretation.real (assignmentWithIntegralValues env (r.integrals.map Prod.fst) Φ r.x t) r.result) :
    ¬ r.Holds .real := by
  simp only [CalculusRule.Holds, shape]
  let slope (h : String) :=
    ((r.integrals.lookup h).map (eval FieldInterpretation.real (Function.update env r.x t))).getD 0
  let Φ (h : String) (w : ℝ) := w * slope h
  apply not_reductionHolds_of_result_undefined env t guards source Φ _ (bad Φ)
  intro i hi
  have eqSlope : slope i.1 = eval FieldInterpretation.real (Function.update env r.x t) i.2 := by
    simp [slope, lookup i hi]
  rw [← eqSlope]
  simpa only [one_mul] using (hasDerivAt_id' t).mul_const (slope i.1)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K]

/-- The source wildcard u may be instantiated by a function of the integration
variable. At each point its value is arbitrary. -/
def assignmentWithUAndX (env : String → K) (z w : K) :=
  Function.update (Function.update env "u" w) "x" z

def WeightedRecurrenceStep (I : FieldInterpretation K) (cs : List Condition) (F H C : Expr) : Prop :=
  ∀ env : String → K, (∀ c ∈ cs, c.Holds I env) → ∀ z w : K,
    Defined I (assignmentWithUAndX env z w) F →
      Defined I env C ∧ Defined I (assignmentWithUAndX env z w) H ∧
        eval I (assignmentWithUAndX env z w) F = eval I env C * eval I (assignmentWithUAndX env z w) H

/-- Full recurrence for a varying weight, on the domain of the original
integrand. The residual primitive Φ alone must have the prescribed derivative. -/
theorem weighted_recurrence_hasDerivAt {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (step : WeightedRecurrenceStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (u : K → K) (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (assignmentWithUAndX env z (u z)) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (assignmentWithUAndX env z (u z)) H) ∧
      ∀ Φ : K → K, HasDerivAt Φ (eval I (assignmentWithUAndX env t (u t)) H) t →
        HasDerivAt (fun z => eval I env C * Φ z) (eval I (assignmentWithUAndX env t (u t)) F) t := by
  have point := step env guards t (u t) src.self_of_nhds
  refine ⟨point.1, ?_, ?_⟩
  · filter_upwards [src] with z hz using (step env guards z (u z) hz).2.1
  · intro Φ deriv
    rw [point.2.2]
    exact deriv.const_mul _

theorem weightedRecurrenceStep_at_fixed_parameter {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (step : WeightedRecurrenceStep I cs F H C) (env : String → K) (guards : ∀ c ∈ cs, c.Holds I env)
    (t : K) (src : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    Defined I env C ∧ (∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) H) ∧
      eval I (Function.update env "x" t) F = eval I env C * eval I (Function.update env "x" t) H := by
  have step' (z : K) := step env guards z (env "u")
  simp only [assignmentWithUAndX, Function.update_eq_self] at step'
  have point := step' t src.self_of_nhds
  exact ⟨point.1, src.mono (fun z h => (step' z h).2.1), point.2.2⟩

theorem rewriting_holds_of_weighted_recurrence {I : FieldInterpretation K} {cs : List Condition} {F H : Expr}
    (step : WeightedRecurrenceStep I cs F H (.int 1)) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env guards t src
  obtain ⟨_, dom, eq⟩ := weightedRecurrenceStep_at_fixed_parameter step env guards t src
  refine ⟨?_, fun Φ slopes => ?_⟩
  · simpa using dom
  · have h := slopes ("I1", H) (by simp)
    simpa [Defined,eval,assignmentWithIntegralValues,eq] using h

theorem scaled_rewriting_holds_of_weighted_recurrence {I : FieldInterpretation K} {cs : List Condition} {F H C : Expr}
    (free : "x" ∉ C.varList ∧ ∀ h ∈ ["I1"], h ∉ C.varList)
    (step : WeightedRecurrenceStep I cs F H C) :
    ReductionHolds I "x" cs F (.app2 .mul C (.var "I1")) [("I1", H)] :=
  SymbolicDerivative.scaled_rewriting_holds_with_definedness F H C free (weightedRecurrenceStep_at_fixed_parameter step)

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.SymbolicDerivative Filter Topology

theorem zpow_eq_zpow_pred_mul_self {x : ℝ} {k : ℤ} (dom : k-1<0 → x≠0) : x^k=x^(k-1)*x := by
  simpa using real_zpow_add_one_of_neg_imp_ne_zero dom

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complex_cosh_half_pi_mul_I : Complex.cosh ((2:ℂ)⁻¹ * ((Real.pi : ℂ)*Complex.I)) = 0 := by
  rw [show (2:ℂ)⁻¹ * ((Real.pi:ℂ)*Complex.I) = ((Real.pi:ℂ)/2)*Complex.I by ring,
    Complex.cosh_mul_I, Complex.cos_pi_div_two]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem zpow_succ_of_ne_zero (u : 𝕜) (m : ℤ) (h : m < 0 → u ≠ 0) : u^(m+1) = u^m*u := by
  simpa using zpow_add_of_defined u m 1 h (by omega)

theorem linear_eq_remainder_add_ratio_mul_linear (a b c d y : 𝕜) (hb : b ≠ 0) :
    c + d*y = (c - a*(d*b⁻¹)) + d*b⁻¹*(a+b*y) := by
  field_simp
  ring

theorem toInt_add_one {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v+1) = some (k+1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

theorem toInt_sub_one {v : 𝕜} {k : ℤ} (h : I.toInt? v = some k) : I.toInt? (v + -1) = some (k + -1) :=
  (I.toInt?_eq _ _).mpr (by rw [(I.toInt?_eq _ _).mp h]; simp)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem hasDerivAt_const_add_mul_variable {𝕜 : Type} [NontriviallyNormedField 𝕜] (a b t : 𝕜) :
    HasDerivAt (fun w => a + b * w) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- The affine substitution `c + d x`. -/
def cPlusDTimesX (c d : String) : Expr := .app2 .add (.var c) (.app2 .mul (.var d) (.var "x"))

theorem eval_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (v : 𝕜) :
    eval I (Function.update env "x" v) (cPlusDTimesX c d) = env c + env d * v := by
  simp [cPlusDTimesX, eval, Function.update, hc, hd]

theorem defined_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) (c d : String) :
    Defined I env (cPlusDTimesX c d) := by
  simp [cPlusDTimesX, Defined]

/-- The assignment induced by `x ↦ c + d x` at `w` is the update at `c + d w`. -/
theorem substitution_env_cPlusDTimesX (I : FieldInterpretation 𝕜) (env : String → 𝕜) {c d : String} (hc : c ≠ "x")
    (hd : d ≠ "x") (w : 𝕜) :
    Substitution.inducedAssignment I (Function.update env "x" w) [("x", cPlusDTimesX c d)] =
      Function.update env "x" (env c + env d * w) := by
  funext n
  by_cases hn : n = "x"
  · subst hn
    simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, eval_cPlusDTimesX I env hc hd]
  · have : ("x" = n) = False := by simp [Ne.symm hn]
    simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, Ne.symm hn, eval, Function.update, hn]

/-- **Affine substitution.** -/
theorem substitutionHolds_cPlusDTimesX {I : FieldInterpretation 𝕜} {cs : List Condition} (H : Expr) {c d : String}
    (hc : c ≠ "x") (hd : d ≠ "x") (hdI : d ≠ "I1")
    (hd0 : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → env d ≠ 0) :
    SubstitutionHolds I "x" cs (H.subst [("x", cPlusDTimesX c d)])
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))
      [("I1", H)] [("I1", cPlusDTimesX c d)] := by
  intro env hcs t hF
  have h0 := hd0 env hcs
  set U : 𝕜 → 𝕜 := fun v => env c + env d * v with hU
  have hσ := substitution_env_cPlusDTimesX I env hc hd
  -- The integrand at `w` is the residual integrand at `U w`.
  have hdefw : ∀ w, Defined I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)]) →
      Defined I (Function.update env "x" (U w)) H := by
    intro w hw
    rw [defined_substitution, hσ] at hw
    exact hw.1
  have hval : ∀ w, eval I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)]) =
      eval I (Function.update env "x" (U w)) H := by
    intro w
    rw [eval_substitution, hσ]
  have hsub : substitutedValueAt I env [("I1", cPlusDTimesX c d)] "x" "I1" t = U t := by
    simp [substitutedValueAt, eval_cPlusDTimesX I env hc hd, hU]
  have hm1 : I.toInt? (-1 : 𝕜) = some (-1) := by simpa using FieldInterpretation.toInt?_cast I (-1)
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    refine ⟨Filter.Eventually.of_forall fun w g hg => ?_, ?_⟩
    · simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at hg
      subst hg
      exact defined_cPlusDTimesX I _ c d
    · rw [hsub]
      -- `x = (u - c) / d` maps a neighbourhood of `U t` into one of `t`.
      have hinv : Tendsto (fun u => (u - env c) / env d) (𝓝 (U t)) (𝓝 t) := by
        have hcont : Continuous (fun u : 𝕜 => (u - env c) / env d) := by fun_prop
        have := hcont.tendsto (U t)
        rwa [show (U t - env c) / env d = t by simp [hU]; field_simp] at this
      filter_upwards [hinv.eventually hF] with u hu
      have hUu : U ((u - env c) / env d) = u := by simp [hU]; field_simp; ring
      simpa [hUu] using hdefw _ hu
  · intro Φ hΦ
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    rw [hsub] at hΦ
    refine ⟨Filter.Eventually.of_forall fun w => ?_, ?_⟩
    · simp [Defined, eval, assignmentWithSubstitutedIntegralValues, Function.update, hm1, h0, hd, hdI]
    · have hfun : (fun v => eval I (assignmentWithSubstitutedIntegralValues I env (([("I1", H)] : List (String × Expr)).map (·.1))
          [("I1", cPlusDTimesX c d)] Φ "x" v)
          (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))) =
          fun v => (env d)⁻¹ * Φ "I1" (U v) := by
        funext v
        simp [eval, assignmentWithSubstitutedIntegralValues, substitutedValueAt, Function.update, hm1, hd, hdI, eval_cPlusDTimesX I env hc hd, hU]
      rw [hfun, hval]
      have hL : HasDerivAt U (env d) t := by
        simpa [hU] using ((hasDerivAt_id t).const_mul (env d)).const_add (env c)
      have h := (hΦ.comp t hL).const_mul (env d)⁻¹
      convert h using 1
      · funext v
        simp
      · field_simp

end

section
open OSR OSR.Calculus Filter Topology

/-- A chain-rule instance with a neighbourhood check in the residual variable.
The inner derivative may vanish. -/
theorem substitutionHolds_of_chain_rule {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {cs : List Condition}
    (F H g K : Expr) (hKx : "x" ∉ K.varList) (hKI : "osrIntegral1" ∉ K.varList)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) g) ∧
      (∀ᶠ u in 𝓝 (eval I (Function.update env "x" t) g), Defined I (Function.update env "x" u) H) ∧
      ∃ v, HasDerivAt (fun x => eval I (Function.update env "x" x) g) v t ∧
        eval I (Function.update env "x" t) F =
          eval I env K * eval I (Function.update env "x" (eval I (Function.update env "x" t) g)) H * v) :
    SubstitutionHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] [("osrIntegral1", g)] := by
  intro env hc t hF
  obtain ⟨hK, hg, hH, v, hd, heq⟩ := h env hc t hF
  have inv (w : 𝕜) (Φ : String → 𝕜 → 𝕜) :
      ∀ n ∈ K.varList, assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w n = env n := by
    intro n hn
    have hx : n ≠ "x" := fun e => hKx (e ▸ hn)
    have hi : n ≠ "osrIntegral1" := fun e => hKI (e ▸ hn)
    simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hi]
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    simpa [substitutedValueAt] using And.intro hg hH
  · intro Φ hΦ
    simp [substitutedValueAt] at hΦ
    constructor
    · apply Filter.Eventually.of_forall
      intro w
      exact ⟨(defined_congr I K (inv w Φ)).2 hK, trivial⟩
    · have eqfun : (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1",g)] Φ "x" w) (.app2 .mul K (.var "osrIntegral1"))) =
          fun w => eval I env K * Φ "osrIntegral1" (eval I (Function.update env "x" w) g) := by
        funext w
        simp only [eval, eval_congr I K (inv w Φ)]
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt]
      change HasDerivAt (fun w => eval I (assignmentWithSubstitutedIntegralValues I env ["osrIntegral1"] [("osrIntegral1", g)] Φ "x" w) _) _ _
      rw [eqfun, heq, mul_assoc]
      exact (hΦ.comp t hd).const_mul _


end

section
open OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_real_linear (a b t : ℝ) :
    HasDerivAt (fun x => a + b*x) b t := by
  simpa using ((hasDerivAt_id t).const_mul b).const_add a

theorem eventually_pos_of_continuousAt {f : ℝ → ℝ} {t : ℝ}
    (h : ContinuousAt f t) (p : 0 < f t) : ∀ᶠ u in 𝓝 t, 0 < f u :=
  h.eventually (Ioi_mem_nhds p)

end

section
open OSR OSR.Calculus Filter Topology

theorem equal_values_across_log_cut (P : ℂ × ℂ → ℂ) (hP : Continuous P)
    (hc : ContinuousAt (fun z => P (z, Complex.log z)) (-1)) :
    P (-1, (Real.pi : ℂ)*Complex.I) = P (-1, -((Real.pi : ℂ)*Complex.I)) := by
  let s := {z : ℂ | z.im < 0}
  have : NeBot (𝓝[s] (-1 : ℂ)) := mem_closure_iff_nhdsWithin_neBot.mp (by
    dsimp [s]
    rw [Complex.closure_setOfPred_im_lt]
    simp)
  have hlog : Tendsto Complex.log (𝓝[s] (-1 : ℂ)) (𝓝 (-((Real.pi : ℂ)*Complex.I))) := by
    simpa [s] using Complex.tendsto_log_nhdsWithin_im_neg_of_re_neg_of_im_zero
      (z := -1) (by norm_num) (by norm_num)
  have hbelow := hP.continuousAt.tendsto.comp
    (tendsto_id.mono_left (nhdsWithin_le_nhds (s := s)) |>.prodMk_nhds hlog)
  simpa [Complex.log_neg_one] using tendsto_nhds_unique hc.continuousWithinAt.tendsto hbelow

def oneOverX : Expr := .app2 .mul (.int 1) (.pow (.var "x") (.int (-1)))

end

section
attribute [local simp] _root_.OSR.Toolkit.intValue_real_neg_one
open OSR OSR.Calculus Filter Topology

theorem substitutionHolds_oneOverX {cs : List Condition} (F H : Expr)
    (step : ∀ (env : String → ℝ), (∀ g ∈ cs, g.Holds FieldInterpretation.real env) → ∀ w : ℝ,
      Defined FieldInterpretation.real (Function.update env "x" w) F →
      w ≠ 0 ∧ Defined FieldInterpretation.real (Function.update env "x" w⁻¹) H ∧
      eval FieldInterpretation.real (Function.update env "x" w⁻¹) H =
      eval FieldInterpretation.real (Function.update env "x" w) F * w^2) :
    SubstitutionHolds FieldInterpretation.real "x" cs F (.app2 .mul (.int (-1)) (.var "osrIntegral1"))
      [("osrIntegral1", H)] [("osrIntegral1", oneOverX)] := by
  intro env guards t source
  obtain ⟨ht, _, eqn⟩ := step env guards t source.self_of_nhds
  have invt : Tendsto (fun u : ℝ => u⁻¹) (𝓝 t⁻¹) (𝓝 t) := by
    have h : ContinuousAt (fun u : ℝ => u⁻¹) t⁻¹ := continuousAt_id.inv₀ (inv_ne_zero ht)
    simpa only [inv_inv] using h.tendsto
  have residual : ∀ᶠ u in 𝓝 t⁻¹, Defined FieldInterpretation.real (Function.update env "x" u) H := by
    filter_upwards [invt source] with u hu
    simpa using (step env guards u⁻¹ hu).2.1
  constructor
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [source] with v hv
      simpa [oneOverX, Defined, eval, FieldInterpretation.real] using (step env guards v hv).1
    · simpa [substitutedValueAt, oneOverX, eval, FieldInterpretation.real] using residual
  · intro Φ hp
    constructor
    · filter_upwards with v
      trivial
    · have hp' := hp ("osrIntegral1", H) (by simp)
      have es : substitutedValueAt FieldInterpretation.real env [("osrIntegral1", oneOverX)] "x" "osrIntegral1" t = t⁻¹ := by
        simp [substitutedValueAt, oneOverX, eval, FieldInterpretation.real]
      change HasDerivAt (Φ "osrIntegral1")
        (eval FieldInterpretation.real (Function.update env "x" (substitutedValueAt FieldInterpretation.real env _ "x" "osrIntegral1" t)) H)
        (substitutedValueAt FieldInterpretation.real env _ "x" "osrIntegral1" t) at hp'
      rw [es] at hp'
      have hd := (hp'.comp t ((hasDerivAt_id' t).inv ht)).neg
      convert hd using 1
      · ext v
        simp [assignmentWithSubstitutedIntegralValues, substitutedValueAt, oneOverX, eval, FieldInterpretation.real]
      · change _ = -(eval FieldInterpretation.real (Function.update env "x" t⁻¹) H * (-1/t^2))
        rw [eqn]
        field_simp

end

section
open OSR OSR.Calculus Filter Topology
variable {K:Type} [NontriviallyNormedField K] (I:FieldInterpretation K) (E:String → K)

abbrev reciprocalOfCTimesXPowerN := powerExpression (productExpression (.var "c") (powerExpression (.var "x") (.var "n"))) (.int (-1))

abbrev xPowerNegativeNOverC := productExpression (powerExpression (.var "x") (productExpression (.int (-1)) (.var "n"))) (powerExpression (.var "c") (.int (-1)))

theorem equalValuesWhereDefined_reciprocalOfCTimesXPowerN : EqualValuesWhereDefined I E reciprocalOfCTimesXPowerN xPowerNegativeNOverC := by
  intro source
  have hm : I.toInt? (-1:K)=some (-1) := (I.toInt?_eq _ _).2 (by norm_num)
  rcases hv : I.toInt? (E "n") with _ | k
  · simp [Defined,eval,hv] at source
  have neg : I.toInt? (-(E "n"))=some (-k) := (I.toInt?_eq _ _).2 (by rw [(I.toInt?_eq _ _).1 hv]; push_cast; rfl)
  simp [Defined,eval,hv,hm] at source
  have nz : 0 < k → E "x"≠0 := by
    intro pos eq; have h := source.2.2
    rw [eq,zero_zpow k pos.ne'] at h
    exact h rfl
  simp [Defined,eval,hv,hm,neg,source.2.1]
  exact nz

end

section
open OSR OSR.Calculus Filter Topology

noncomputable def sampleWithBZeroAndGivenAF (a f : ℝ) (s:String) : ℝ :=
  if s="a" then a else if s="f" then f else if s="b" then 0 else 1

end

section
open OSR

noncomputable def sqrtOfAPlusBTimesSquareValue (a b x : ℝ) := Real.sqrt (a+b*x^2)

noncomputable def sqrtOverCTimesXValue (a b c x : ℝ) := sqrtOfAPlusBTimesSquareValue a b x / (c*x)

theorem hasDerivAt_sqrtOverCTimesXValue (a b c t : ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    HasDerivAt (sqrtOverCTimesXValue a b c)
      ((b*t / sqrtOfAPlusBTimesSquareValue a b t * (c*t) - sqrtOfAPlusBTimesSquareValue a b t*c) / (c*t)^2) t := by
  have sqd : HasDerivAt (fun x:ℝ => a+b*x^2) (b*(2*t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul b).const_add a
  have rd : HasDerivAt (sqrtOfAPlusBTimesSquareValue a b) (b*t/sqrtOfAPlusBTimesSquareValue a b t) t := by
    have d := (Real.hasDerivAt_sqrt hp.ne').comp t sqd
    apply d.congr_deriv
    dsimp [sqrtOfAPlusBTimesSquareValue]
    ring
  exact rd.div ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one c)) ct

end

section
open OSR OSR.Calculus

theorem mul_int_mul_zpow_sub_one (t : ℝ) (n : ℤ) (defined_ : n < 0 → t ≠ 0) :
    t * (n * t^(n-1)) = n * t^n := by
  by_cases zero : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · simp [zero_zpow _ nn]
  · rw [zpow_sub₀ zero]
    field_simp [zero]

theorem hasDerivAt_sqrt_ratio_zero_of_proportional (a b d e t : ℝ) (h : b*d-a*e=0)
    (p : 0 < a+b*t^2) (q : 0 < d+e*t^2) :
    HasDerivAt (fun x : ℝ => Real.sqrt (a+b*x^2)*(Real.sqrt (d+e*x^2))⁻¹) 0 t := by
  have rt (A B : ℝ) (pos : 0 < A+B*t^2) :
      HasDerivAt (fun x : ℝ => Real.sqrt (A+B*x^2)) (B*t / Real.sqrt (A+B*t^2)) t := by
    have d₂ : HasDerivAt (fun x : ℝ => A+B*x^2) (B*(2*t)) t := by
      simpa using ((hasDerivAt_pow 2 t).const_mul B).const_add A
    apply ((Real.hasDerivAt_sqrt pos.ne').comp t d₂).congr_deriv
    ring
  have z₁ := (Real.sqrt_pos.mpr p).ne'
  have z₂ := (Real.sqrt_pos.mpr q).ne'
  have der := (rt a b p).div (rt d e q) z₂
  simp only [div_eq_mul_inv] at der
  apply der.congr_deriv
  apply mul_eq_zero_of_left
  apply sub_eq_zero.mpr
  have cancel (A D : ℝ) (nzA:A≠0) (nzD:D≠0) (cross : b*t*D^2=e*t*A^2) :
      b*t*A⁻¹*D = A*(e*t*D⁻¹) := by
    field_simp [nzA,nzD]
    linear_combination cross
  apply cancel _ _ z₁ z₂
  rw [Real.sq_sqrt p.le,Real.sq_sqrt q.le]
  linear_combination t*h

end

section
open OSR OSR.Calculus Filter Topology

theorem zpow_mul_int_mul_zpow_sub_one (t : ℝ) (m n : ℤ)
    (dm : m < 0 → t ≠ 0) (dn : n < 0 → t ≠ 0) :
    t^(m+1)*((n:ℝ)*t^(n-1)) = (n:ℝ)*t^(m+n) := by
  by_cases z : t=0
  · subst t
    by_cases nn : n=0
    · simp [nn]
    · have h₁ : m+1 ≠ 0 := by by_contra h; exact dm (by omega) rfl
      have h₂ : m+n ≠ 0 := by by_contra h; by_cases q:m<0;exact dm q rfl;exact dn (by omega) rfl
      simp [zero_zpow _ h₁,zero_zpow _ h₂]
  · rw [show t^(m+n)=t^(m+1)*t^(n-1) by rw [← zpow_add₀ z];congr 1;ring]
    ring

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology

theorem eventually_ne_zero_of_neg_exponent {f:ℝ → ℝ} {y:ℝ} (k:ℤ) (hc:Continuous f) (h:k<0 → f y ≠ 0) :
    ∀ᶠ u in 𝓝 y, k<0 → f u ≠ 0 := by
  by_cases hk:k<0
  · filter_upwards [hc.continuousAt.eventually_ne (h hk)] with u hu using fun _ => hu
  · exact Eventually.of_forall (fun _ z => False.elim (hk z))

def sampleWithCEZero (k:String) : ℝ := if k="c" ∨ k="e" then 0 else 1

end

section
open OSR OSR.Calculus Filter Topology

def sampleWithBCEZeroAndQNegative (k:String) : ℝ := if k="c" ∨ k="e" ∨ k="b" then 0 else if k="q" then -2 else 1

def sampleForInverseFunctionPowerBoundary (hyper raise : Bool) (k:String) : ℝ :=
  if k="a" then 2 else if k="e" then (if hyper then 1 else -1) else if k="p" && raise then -2 else 1

theorem false_of_int_and_half_shift_int {p:ℝ} {a b:ℤ} (ha:intValue? p=some a)
    (hb : intValue? (p+(1/2))=some b ∨ intValue? (p+ -(1/2))=some b) : False := by
  have P := (intValue?_eq_some_iff _ _).1 ha
  rcases hb with h | h
  · have H := (intValue?_eq_some_iff _ _).1 h
    have e : (2:ℤ)*(b-a)=1 := by exact_mod_cast (show (2:ℝ)*((b:ℝ)-(a:ℝ))=1 by linarith)
    omega
  · have H := (intValue?_eq_some_iff _ _).1 h
    have e : (2:ℤ)*(a-b)=1 := by exact_mod_cast (show (2:ℝ)*((a:ℝ)-(b:ℝ))=1 by linarith)
    omega

end

section
open OSR OSR.Calculus Filter Topology
variable {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K) (E : String → K)


abbrev cOverAPlusBTimesExpression (X : Expr) := _root_.OSR.Toolkit.reciprocalExpression (productExpression (.var "c") (_root_.OSR.Toolkit.reciprocalExpression (sumExpression (.var "a") (productExpression (.var "b") X))))

abbrev aOverCPlusBTimesExpressionOverC (X : Expr) := sumExpression (productExpression (.var "a") (_root_.OSR.Toolkit.reciprocalExpression (.var "c"))) (productExpression (productExpression (.var "b") X) (_root_.OSR.Toolkit.reciprocalExpression (.var "c")))

theorem equalValuesWhereDefined_reciprocal_affine (X : Expr) : EqualValuesWhereDefined I E (_root_.OSR.Toolkit.cOverAPlusBTimesExpression X) (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC X) := by
  have neg : I.toInt? (-1:K)=some (-1) := by simpa using I.toInt?_cast (-1)
  intro source
  simp [Defined, eval, neg] at source ⊢
  exact ⟨⟨source.2.1,source.1.1,source.2.1⟩,by ring⟩

theorem equalValuesWhereDefined_unary_operation {L R : Expr} (op : UnaryOperation) (h : EqualValuesWhereDefined I E L R) :
    EqualValuesWhereDefined I E (.app1 op L) (.app1 op R) := by
  intro src
  cases op <;> simp only [Defined,eval] at src ⊢ <;> first
    | (obtain ⟨hd,he⟩ := h src; exact ⟨hd,congrArg _ he⟩)
    | (obtain ⟨hd,he⟩ := h src.1; exact ⟨⟨hd, he ▸ src.2⟩,congrArg _ he⟩)



/-- Both transformations lift to an arbitrary expression in x as a common weight. -/
theorem equalValuesWhereDefined_mul_exp_reciprocal_affine (U : Expr) (op : UnaryOperation) : EqualValuesWhereDefined I E
    (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.variableX)))))
    (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.variableX))))) :=
  equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_reciprocal_affine I E _))))

theorem equalValuesWhereDefined_mul_power_reciprocal_affine (U : Expr) (op : UnaryOperation) : EqualValuesWhereDefined I E
    (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.xPowerN)) (.var "m")))
    (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.xPowerN)) (.var "m"))) :=
  equalValuesWhereDefined_productExpression I E _ (equalValuesWhereDefined_powerExpression I E _ (equalValuesWhereDefined_unary_operation I E _ (equalValuesWhereDefined_reciprocal_affine I E _)))

theorem mul_exp_reciprocal_affine_holds (op : UnaryOperation) (U : Expr) :
    ReductionHolds I "x" [] (productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.variableX)))))
      (.var "I1") [("I1",productExpression U (.app1 .exp (productExpression (.var "n") (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.variableX)))))] :=
  rewriting_holds_of_equal_values I fun _ _ _ => equalValuesWhereDefined_mul_exp_reciprocal_affine I _ U op

theorem mul_power_reciprocal_affine_holds (op : UnaryOperation) (U : Expr) :
    ReductionHolds I "x" [] (productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.cOverAPlusBTimesExpression _root_.OSR.Toolkit.xPowerN)) (.var "m")))
      (.var "I1") [("I1",productExpression U (powerExpression (.app1 op (_root_.OSR.Toolkit.aOverCPlusBTimesExpressionOverC _root_.OSR.Toolkit.xPowerN)) (.var "m")))] :=
  rewriting_holds_of_equal_values I fun _ _ _ => equalValuesWhereDefined_mul_power_reciprocal_affine I _ U op

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.SymbolicDerivative Filter Topology

/-- Over ℂ, a square root defined near `t` (radicand off the negative reals or zero) has its
radicand off the cut at `t` unless the radicand has a double zero there: a radicand with a
simple zero at `t` takes negative real values arbitrarily close to `t`. -/
theorem slitPlane_of_eventually_defined {u : ℂ → ℂ} {u' t : ℂ} (hu : HasStrictDerivAt u u' t)
    (h : ∀ᶠ v in 𝓝 t, u v ∈ Complex.slitPlane ∨ u v = 0) (h0 : u t = 0 → u' ≠ 0) :
    u t ∈ Complex.slitPlane := by
  rcases h.self_of_nhds with hs | hz
  · exact hs
  · exfalso
    have hmap := hu.map_nhds_eq (h0 hz)
    have h' : ∀ᶠ w in 𝓝 (u t), w ∈ Complex.slitPlane ∨ w = 0 := by
      rw [← hmap]; exact Filter.eventually_map.2 h
    rw [hz] at h'
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h'
    have hw := hball (y := ((-(ε / 2) : ℝ) : ℂ)) (by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (by linarith)]
      linarith)
    rcases hw with hw | hw
    · rw [Complex.mem_slitPlane_iff] at hw
      simp at hw
      linarith
    · have : (-(ε / 2) : ℝ) = 0 := by exact_mod_cast hw
      linarith

end

section
open OSR.Toolkit
open OSR OSR.Calculus OSR.IntegrationFindings




end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

/-- **One residual integral times a constant** `K I₁`: the integrand is pointwise `K H`. -/
theorem reductionHolds_const_mul_integral {cs : List Condition} (F H K : Expr)
    (hK : "x" ∉ K.varList ∧ ∀ h ∈ ["osrIntegral1"], h ∉ K.varList)
    (hobl : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ t : 𝕜,
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) F) →
      Defined I env K ∧
      (∀ᶠ v in 𝓝 t, Defined I (Function.update env "x" v) H) ∧
      eval I (Function.update env "x" t) F =
        eval I env K * eval I (Function.update env "x" t) H) :
    ReductionHolds I "x" cs F (.app2 .mul K (.var "osrIntegral1")) [("osrIntegral1", H)] := by
  intro env hcs t hF
  obtain ⟨hk, hd, heq⟩ := hobl env hcs t hF
  refine ⟨?_, fun Φ hΦ => ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    exact hd
  · have hΦ₁ : HasDerivAt (Φ "osrIntegral1") (eval I (Function.update env "x" t) H) t := hΦ ("osrIntegral1", H) (by simp)
    refine ⟨Filter.Eventually.of_forall fun v => ?_, ?_⟩
    · simp only [List.map_cons, List.map_nil, Defined, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).2,
        hk, true_and]
    · have hfun : (fun v => eval I (assignmentWithIntegralValues env (([("osrIntegral1", H)] : List (String × Expr)).map (·.1))
          Φ "x" v) (.app2 .mul K (.var "osrIntegral1"))) = fun v => eval I env K * Φ "osrIntegral1" v := by
        funext v
        simp only [List.map_cons, List.map_nil, eval, (eval_assignmentWithIntegralValues_const hK.1 hK.2 env Φ v).1]
        simp [assignmentWithIntegralValues]
      rw [hfun, heq]
      exact hΦ₁.const_mul _

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}
open Lean.Parser.Tactic


end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

def leftFactorOrOne : Expr → Expr
  | .app2 .mul k _ => k
  | _ => .int 1

theorem linear_inverse_apply_linear (a b u : ℝ) (hb : b≠0) : -(a*b⁻¹)+(a+b*u)*b⁻¹ = u := by
  field_simp
  ring

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complex_log_two_ne_zero : Complex.log 2 ≠ 0 := by
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_log (by norm_num)]
  exact_mod_cast (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_linear_ne_zero_of_one_lt_or_lt_neg_one : (∀ a, FieldInterpretation.real.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
    ∀ a, FieldInterpretation.real.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  refine ⟨fun a (h : 1 < a) => ⟨?_, ?_, ?_⟩, fun a (h : a < -1) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

theorem complex_linear_ne_zero_of_one_lt_or_lt_neg_one :
    (∀ a, FieldInterpretation.complex.lt 1 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬2 * a + -1 = 0) ∧
      ∀ a, FieldInterpretation.complex.lt a (-1) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬2 * a + 1 = 0 := by
  constructor <;> intro a h <;> simp only [FieldInterpretation.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem power_bounds_near_one {v : ℝ} (h1 : 1 / 2 < v) (h2 : v < 2) :
    (0 < v ∧ 1 / 4 < v ^ 2 ∧ v ^ 2 < 4) ∧ 0 < v ^ 3 ∧ 1 / 16 < v ^ 4 ∧ v ^ 4 < 4 * v ^ 2 ∧
      0 < (v - 1 / 2) * (2 - v) := by
  have h0 : 0 < v := by linarith
  have h3 : 1 / 4 < v ^ 2 := by nlinarith
  have h4 : v ^ 2 < 4 := by nlinarith
  exact ⟨⟨h0, h3, h4⟩, by positivity, by nlinarith, by nlinarith,
    mul_pos (by linarith) (by linarith)⟩

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {α : Type} [Field α]

theorem substitution_env_congr (I : FieldInterpretation α) (ρ : String → α) :
    ∀ σ σ' : Substitution, List.Forall₂ (fun p q => p.1 = q.1 ∧ eval I ρ p.2 = eval I ρ q.2) σ σ' →
      ∀ n, Substitution.inducedAssignment I ρ σ n = Substitution.inducedAssignment I ρ σ' n
  | [], [], _, n => rfl
  | p :: σ, q :: σ', .cons ⟨hk, hv⟩ h, n => by
    have ih := substitution_env_congr I ρ σ σ' h n
    by_cases hn : p.1 = n
    · simp [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, hn, ← hk, hv]
    · simpa [Substitution.inducedAssignment, Substitution.apply, Substitution.find?, hn, ← hk] using ih

theorem substitution_apply_defined (I : FieldInterpretation α) (ρ : String → α) :
    ∀ σ : Substitution, (∀ p ∈ σ, Defined I ρ p.2) → ∀ n, Defined I ρ (σ.apply n)
  | [], _, n => by simp [Substitution.apply, Substitution.find?, Defined]
  | p :: σ, h, n => by
    by_cases hn : p.1 = n
    · simpa [Substitution.apply, Substitution.find?, hn] using h p (by simp)
    · have := substitution_apply_defined I ρ σ (fun q hq => h q (by simp [hq])) n
      simpa [Substitution.apply, Substitution.find?, hn] using this

/-- Replacing subterms by others with the same values keeps the value, and keeps definedness
when the new subterms are defined. -/
theorem defined_and_eval_subst_congr (I : FieldInterpretation α) (ρ : String → α) (K : Expr) (σ σ' : Substitution)
    (h : List.Forall₂ (fun p q => p.1 = q.1 ∧ eval I ρ p.2 = eval I ρ q.2) σ σ')
    (hd : ∀ p ∈ σ', Defined I ρ p.2) :
    (Defined I ρ (K.subst σ) → Defined I ρ (K.subst σ')) ∧
      eval I ρ (K.subst σ) = eval I ρ (K.subst σ') := by
  have henv : Substitution.inducedAssignment I ρ σ = Substitution.inducedAssignment I ρ σ' := funext (substitution_env_congr I ρ σ σ' h)
  refine ⟨fun hK => ?_, by rw [eval_substitution, eval_substitution, henv]⟩
  rw [defined_substitution] at hK ⊢
  exact ⟨henv ▸ hK.1, fun n _ => substitution_apply_defined I ρ σ' hd n⟩

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

/-- **Affine substitution up to identities.** -/
theorem substitutionHolds_cPlusDTimesX_of_equal_values {I : FieldInterpretation 𝕜} {cs : List Condition} (F H : Expr) {c d : String}
    (hc : c ≠ "x") (hd : d ≠ "x") (hdI : d ≠ "I1")
    (hd0 : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → env d ≠ 0)
    (hF : ∀ env : String → 𝕜, (∀ k ∈ cs, k.Holds I env) → ∀ w,
      (Defined I (Function.update env "x" w) F →
        Defined I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)])) ∧
      eval I (Function.update env "x" w) F =
        eval I (Function.update env "x" w) (H.subst [("x", cPlusDTimesX c d)])) :
    SubstitutionHolds I "x" cs F
      (.app2 .mul (.app2 .mul (.int 1) (.pow (.var d) (.int (-1)))) (.var "I1"))
      [("I1", H)] [("I1", cPlusDTimesX c d)] := by
  intro env hcs t hFt
  have h := substitutionHolds_cPlusDTimesX (I := I) (cs := cs) H hc hd hdI hd0 env hcs t
    (hFt.mono fun w hw => (hF env hcs w).1 hw)
  refine ⟨h.1, fun Φ hΦ => ?_⟩
  obtain ⟨h1, h2⟩ := h.2 Φ hΦ
  exact ⟨h1, by rwa [(hF env hcs t).2]⟩

end

section
open OSR OSR.Calculus Filter Topology

theorem sqrtOverCTimesXValue_ne_zero (a b c t:ℝ) (hp : 0 < a+b*t^2) (ct : c*t ≠ 0) :
    sqrtOverCTimesXValue a b c t ≠ 0 := div_ne_zero (Real.sqrt_pos.mpr hp).ne' ct

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

/-- Integer powers preserve the double-angle identity, including at a zero
of either factor for the nonnegative exponents admitted by the source. -/
theorem zpow_mul_zpow_eq_double_angle_zpow (S C D : K) (n : ℤ) (angle : D=2*S*C)
    (hs : n<0 → S≠0) (hc : n<0 → C≠0) :
    (n<0 → D≠0) ∧ S^n*C^n=((2:K)^n)⁻¹*D^n := by
  subst D
  refine ⟨fun neg => mul_ne_zero (mul_ne_zero two_ne_zero (hs neg)) (hc neg),?_⟩
  rw [mul_zpow,mul_zpow]
  field_simp [zpow_ne_zero n (two_ne_zero : (2:K)≠0)]

end

section
open OSR OSR.Calculus OSR.Toolkit





abbrev conditionWEqualsV := Condition.eq (variableExpression "w") (variableExpression "v")

abbrev uTimesProductOfHyperbolicPowers (f : Expr → Expr) := productExpression (productExpression (variableExpression "u") (powerExpression (f (variableExpression "v")) (variableExpression "p"))) (powerExpression (f (variableExpression "w")) (variableExpression "q"))

abbrev uTimesPowerOfHyperbolicOfDoubleAngle (f : Expr → Expr) := productExpression (variableExpression "u") (powerExpression (f (variableExpression "v")) (sumExpression (variableExpression "p") (variableExpression "q")))

abbrev reciprocalOfTwoPowerP := productExpression (.int 1) (powerExpression (powerExpression (.int 2) (variableExpression "p")) (.int (-1)))

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K]

/-- At each input point, negative powers require a nonzero base. -/
theorem zpow_mul_zpow_eq_and_base_ne_zero (y : K) (p q : ℤ)
    (hp : p < 0 → y ≠ 0) (hq : q < 0 → y ≠ 0) :
    (p+q < 0 → y ≠ 0) ∧ y^p*y^q = y^(p+q) := by
  by_cases zero : y=0
  · have pn : 0≤p := by by_contra! h; exact hp h zero
    have qn : 0≤q := by by_contra! h; exact hq h zero
    refine ⟨by omega,?_⟩
    lift p to ℕ using pn with i
    lift q to ℕ using qn with j
    rw [← Nat.cast_add,zpow_natCast,zpow_natCast,zpow_natCast,_root_.pow_add]
  · exact ⟨fun _ => zero,(zpow_add₀ zero ..).symm⟩

theorem weightedRecurrenceStep_hyperbolic_double_angle (I : FieldInterpretation K) (f : Expr → Expr) (fn : K → K) (dom : K → Prop)
    (val : ∀ (e : String → K) (a : Expr), eval I e (f a)=fn (eval I e a))
    (ok : ∀ (e : String → K) (a : Expr), Defined I e (f a) ↔ Defined I e a ∧ dom (eval I e a)) :
    WeightedRecurrenceStep I [conditionWEqualsV] (uTimesProductOfHyperbolicPowers f) (uTimesPowerOfHyperbolicOfDoubleAngle f) (.int 1) := by
  intro env guards z weight src
  have eq := guards conditionWEqualsV (by simp)
  simp [Condition.Holds,Defined,eval] at eq
  rcases hp : I.toInt? (env "p") with _|p
  · simp [Defined,eval,assignmentWithUAndX,hp] at src
  rcases hq : I.toInt? (env "q") with _|q
  · simp [Defined,eval,assignmentWithUAndX,hq] at src
  have hs : I.toInt? (env "p"+env "q")=some (p+q) := (I.toInt?_eq _ _).2 (by
    rw [(I.toInt?_eq _ _).1 hp,(I.toInt?_eq _ _).1 hq];simp)
  simp [Defined,eval,assignmentWithUAndX,ok,val,hp,hq,eq,and_assoc] at src
  obtain ⟨neg,law⟩ := zpow_mul_zpow_eq_and_base_ne_zero (fn (env "v")) p q src.2.1 src.2.2.2
  simpa [Defined,eval,assignmentWithUAndX,ok,val,hp,hq,hs,eq,mul_assoc,law] using
    (show dom (env "v") ∧ (p+q<0 → fn (env "v")≠0) from ⟨src.1,neg⟩)

end

section
open OSR OSR.Calculus OSR.Toolkit
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

abbrev dPowerP := Expr.pow (.var "d") (.var "p")

omit [CharZero K] in
theorem zpow_eq_mul_zpow_mul_inv_zpow (A D U V : K) (j : ℤ) (e : A=D*U/V) (adm : j<0 → A≠0) :
    (j<0 → D≠0 ∧ U≠0) ∧ A^j=D^j*U^j*(V^j)⁻¹ := by
  constructor
  · intro hn
    constructor <;> intro eq <;> apply adm hn <;> simp [e,eq]
  · rw [e,div_zpow,mul_zpow,div_eq_mul_inv]

end

section
open Lean.Parser.Tactic
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem one_le_norm_intCast_real (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℝ)‖ := by
  rw [Int.norm_cast_real, Int.norm_eq_abs]
  exact_mod_cast Int.one_le_abs hn

theorem one_le_norm_intCast_complex (n : ℤ) (hn : n ≠ 0) : 1 ≤ ‖(n : ℂ)‖ := by
  rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.norm_real]
  exact one_le_norm_intCast_real n hn

end

section
open Lean.Parser.Tactic
open OSR OSR.Calculus OSR.Toolkit Filter Topology
variable {K : Type} [RCLike K]

theorem slope_eq_zero_of_eventually_int (sep : ∀ n : ℤ, n ≠ 0 → 1 ≤ ‖(n : K)‖) {a b c t : K}
    (hi : ∀ᶠ w in 𝓝 t, ∃ n : ℤ, c*(a+b*w) = n) : c*b = 0 := by
  have hd : HasDerivAt (fun w : K => c*(a+b*w)) (c*b) t := by
    simpa using (((hasDerivAt_id t).const_mul b).const_add a).const_mul c
  exact deriv_eq_zero_of_eventually_eq hd
    (eventually_eq_of_eventually_int_of_norm sep hd.continuousAt hi)

end

section
open OSR OSR.Calculus OSR.FractionalPower RealCounterexample

theorem sample_exponents_are_rational : (∃ q : ℚ, (1 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (5 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (7 / 2 : ℝ) = q) ∧
    (∃ q : ℚ, (-(1 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(3 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(5 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (-(7 / 2) : ℝ) = q) ∧
    (∃ q : ℚ, (0 : ℝ) = q) ∧
    (∃ q : ℚ, (1 : ℝ) = q) ∧
    (∃ q : ℚ, (2 : ℝ) = q) ∧
    (∃ q : ℚ, (3 : ℝ) = q) ∧
    (∃ q : ℚ, (4 : ℝ) = q) ∧
    (∃ q : ℚ, (5 : ℝ) = q) ∧
    (∃ q : ℚ, (-1 : ℝ) = q) ∧
    (∃ q : ℚ, (-2 : ℝ) = q) ∧
    (∃ q : ℚ, (-3 : ℝ) = q) ∧
    (∃ q : ℚ, (-4 : ℝ) = q) :=
  ⟨⟨1 / 2, by norm_num⟩,
    ⟨3 / 2, by norm_num⟩,
    ⟨5 / 2, by norm_num⟩,
    ⟨7 / 2, by norm_num⟩,
    ⟨-1 / 2, by norm_num⟩,
    ⟨-3 / 2, by norm_num⟩,
    ⟨-5 / 2, by norm_num⟩,
    ⟨-7 / 2, by norm_num⟩,
    ⟨0, by norm_num⟩,
    ⟨1, by norm_num⟩,
    ⟨2, by norm_num⟩,
    ⟨3, by norm_num⟩,
    ⟨4, by norm_num⟩,
    ⟨5, by norm_num⟩,
    ⟨-1, by norm_num⟩,
    ⟨-2, by norm_num⟩,
    ⟨-3, by norm_num⟩,
    ⟨-4, by norm_num⟩⟩

theorem real_root_one_and_four : FieldInterpretation.real.root 1 2 = 1 ∧ FieldInterpretation.real.root 4 2 = 2 := by
  refine ⟨Real.sqrt_one, ?_⟩
  change Real.sqrt 4 = 2
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem real_inverse_hyperbolic_defined_iff (x : ℝ) : FieldInterpretation.real.fnDefined .arcsinh x ∧
    (FieldInterpretation.real.fnDefined .arctanh x ↔ -1 < x ∧ x < 1) ∧
    (FieldInterpretation.real.fnDefined .arccosh x ↔ 1 ≤ x) :=
  ⟨trivial, Iff.rfl, Iff.rfl⟩

theorem real_inverse_hyperbolic_sample_values : 1 < RealFunctions.csc 1 ∧ FieldInterpretation.real.fn .arcsinh 0 = 0 ∧
    FieldInterpretation.real.fn .arctanh 0 = 0 ∧ -1 < (RealFunctions.coth 1)⁻¹ ∧ (RealFunctions.coth 1)⁻¹ < 1 := by
  have h : (RealFunctions.coth 1)⁻¹ = Real.tanh 1 := by rw [RealFunctions.coth, one_div, inv_inv]
  refine ⟨?_, Real.arsinh_zero, Real.artanh_zero, ?_, ?_⟩
  · rw [RealFunctions.csc, one_div]
    exact (one_lt_inv₀ RealCounterexample.sin_one_pos).2 (Real.sin_lt one_pos)
  · rw [h]
    exact Real.neg_one_lt_tanh 1
  · rw [h]
    exact Real.tanh_lt_one 1

theorem exists_toInt_real_one : ∃ n, FieldInterpretation.real.toInt? 1 = some n :=
  ⟨1, (FieldInterpretation.real.toInt?_eq _ _).2 (by norm_num)⟩

theorem arccosh_one_defined_and_eq_zero : FieldInterpretation.real.fnDefined .arccosh 1 ∧
    FieldInterpretation.real.fn .arccosh 1 = 0 := ⟨show (1 : ℝ) ≤ 1 from le_rfl, show Real.arcosh 1 = 0 by simp
      [Real.arcosh]⟩

theorem arcsinh_one_defined_and_pos : FieldInterpretation.real.fnDefined .arcsinh 1 ∧
    0 < FieldInterpretation.real.fn .arcsinh 1 := ⟨trivial, Real.arsinh_pos_iff.2 one_pos⟩

theorem arccos_one_and_arcsin_one_values : FieldInterpretation.real.fnDefined .arccos 1 ∧ FieldInterpretation.real.fnDefined .arcsin 1 ∧
    FieldInterpretation.real.fn .arccos 1 = 0 ∧ 0 < FieldInterpretation.real.fn .arcsin 1 := by
  refine ⟨show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num, show (-1 : ℝ) ≤ 1 ∧ (1 : ℝ) ≤ 1 by norm_num,
    Real.arccos_one, ?_⟩
  change 0 < Real.arcsin 1
  rw [Real.arcsin_one]
  positivity

theorem arccos_arcsin_defined_of_half_lt {v : ℝ} (h : 1 / 2 < v) : FieldInterpretation.real.fnDefined .arccos (v⁻¹ * (1 / 2)) ∧
    FieldInterpretation.real.fnDefined .arcsin (v⁻¹ * (1 / 2)) := by
  have e : v⁻¹ * (1 / 2) = (2 * v)⁻¹ := by
    rw [mul_inv]
    ring
  rw [e]
  have h1 : 0 < (2 * v)⁻¹ := inv_pos.2 (by linarith)
  have h2 : (2 * v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact ⟨⟨by linarith, h2⟩, ⟨by linarith, h2⟩⟩

theorem arcsinh_def (v : ℝ) : FieldInterpretation.real.fnDefined .arcsinh v := trivial

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem real_pow_four (u : ℝ) : PowerExtension.real.pow u 4 = u ^ 4 := by
  change u ^ (4 : ℝ) = u ^ 4
  exact_mod_cast Real.rpow_natCast u 4

theorem real_pow_defined_iff (u p : ℝ) :
    PowerExtension.real.powDefined u p ↔ 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k := Iff.rfl

theorem real_lt_iff (u v : ℝ) : FieldInterpretation.real.lt u v ↔ u < v := Iff.rfl

theorem real_root_two_eq (u : ℝ) : FieldInterpretation.real.root u 2 = Real.sqrt u := rfl

theorem real_root_defined_two_iff (u : ℝ) : FieldInterpretation.real.rootDefined u 2 ↔ 0 ≤ u := by
  simp [FieldInterpretation.real, intValue?_eq_some_iff]

/-- A nonzero base of the power `-1`. -/
theorem base_ne_zero_of_neg_one_power {u : ℝ} {q : Prop} (hq : q → u ≠ 0)
    (h : q ∨ (0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, (-1 : ℝ) = k)) : u ≠ 0 :=
  h.elim hq fun h => h.elim (fun h => h.ne') fun h => h.1

/-- A power with a half-integer exponent has a positive base. -/
theorem pos_of_half_integer_power {u p : ℝ} (hp : ∃ k : ℤ, FieldInterpretation.real.toInt? (p + 2⁻¹) = some k)
    (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : 0 < u := by
  rcases h with h | ⟨-, k, hk⟩
  · exact h
  · obtain ⟨j, hj⟩ := hp
    have hj := (FieldInterpretation.real.toInt?_eq _ _).1 hj
    rw [hk] at hj
    have h1 : 2 * k + 1 = 2 * j := by
      have h2 : (2 * k + 1 : ℝ) = 2 * j := by
        have hj' : (k : ℝ) + 2⁻¹ = j := hj
        linarith
      exact_mod_cast h2
    omega

theorem real_pow_add_half {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExtension.real.pow u (p + 2⁻¹) = PowerExtension.real.pow u p * √u := by
  change u ^ (p + 2⁻¹) = u ^ p * √u
  rw [Real.rpow_add h, Real.sqrt_eq_rpow, one_div]

theorem real_pow_eq_sqrt_mul_pow_sub_half {u : ℝ} (p : ℝ) (h : 0 < u) :
    PowerExtension.real.pow u p = √u * PowerExtension.real.pow u (p + -2⁻¹) := by
  have e := real_pow_add_half (p + -2⁻¹) h
  rw [neg_add_cancel_right] at e
  rw [e, mul_comm]

theorem real_pow_eq (u p : ℝ) : PowerExtension.real.pow u p = u ^ p := rfl

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A parameter ratio may depend on x in the syntax, but become constant on the input domain. -/
theorem substitution_holds_real_of_local_scale {cs : List Condition} (F H g K : Expr) (hKI : "I1" ∉ K.varList)
    (obligation : ∀ env : String → ℝ, (∀ c ∈ cs, c.Holds FieldInterpretation.real env) → ∀ t : ℝ,
      (∀ᶠ v in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" v) F) →
      let gf := fun w => eval FieldInterpretation.real (Function.update env "x" w) g
      ∃ k slope : ℝ,
        (∀ᶠ w in 𝓝 t, Defined FieldInterpretation.real (Function.update env "x" w) K ∧
          eval FieldInterpretation.real (Function.update env "x" w) K = k ∧
          Defined FieldInterpretation.real (Function.update env "x" w) g) ∧
        (∀ᶠ y in 𝓝 (gf t), Defined FieldInterpretation.real (Function.update env "x" y) H) ∧
        HasDerivAt gf slope t ∧
        eval FieldInterpretation.real (Function.update env "x" t) F =
          k * eval FieldInterpretation.real (Function.update env "x" (gf t)) H * slope) :
    SubstitutionHolds FieldInterpretation.real "x" cs F (.app2 .mul K (.var "I1"))
      [("I1",H)] [("I1",g)] := by
  intro env hc t hF
  obtain ⟨k, slope, hK, hH, hd, heq⟩ := obligation env hc t hF
  let gf := fun v => eval FieldInterpretation.real (Function.update env "x" v) g
  have hsub (v : ℝ) : substitutedValueAt FieldInterpretation.real env [("I1",g)] "x" "I1" v = gf v := by
    simp [substitutedValueAt, gf]
  refine ⟨?_, ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    subst i
    constructor
    · filter_upwards [hK] with w hw
      intro r hr
      simp at hr
      exact hr ▸ hw.2.2
    · simpa only [hsub] using hH
  · intro Φ hΦ
    have hI := hΦ ("I1",H) (by simp)
    simp only [hsub] at hI
    have hKenv (v : ℝ) :
        eval FieldInterpretation.real (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v) K =
          eval FieldInterpretation.real (Function.update env "x" v) K ∧
        (Defined FieldInterpretation.real (assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v) K ↔
          Defined FieldInterpretation.real (Function.update env "x" v) K) := by
      have hρ (s : String) (hs : s ∈ K.varList) :
          assignmentWithSubstitutedIntegralValues FieldInterpretation.real env ["I1"] [("I1",g)] Φ "x" v s = Function.update env "x" v s := by
        have hn : s ≠ "I1" := by intro hh; exact hKI (hh ▸ hs)
        by_cases hx : s = "x" <;> simp [assignmentWithSubstitutedIntegralValues, Function.update, hx, hn]
      exact ⟨Calculus.eval_congr _ _ hρ, Calculus.defined_congr _ _ hρ⟩
    constructor
    · filter_upwards [hK] with v hv
      simpa only [List.map_cons, List.map_nil, Defined, (hKenv v).2, and_true] using hv.1
    · rw [heq]
      apply (((hI.comp t hd).const_mul k).congr_deriv (by ring)).congr_of_eventuallyEq
      filter_upwards [hK] with v hv
      simp only [List.map_cons,List.map_nil,eval,(hKenv v).1,hv.2.1]
      simp [gf, assignmentWithSubstitutedIntegralValues, hsub]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem complex_linear_ne_zero_of_two_lt_or_lt_neg_two : (∀ a, FieldInterpretation.complex.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, FieldInterpretation.complex.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  constructor <;> intro a h <;> simp only [FieldInterpretation.complex] at h <;>
    refine ⟨?_, ?_, ?_⟩ <;> intro h' <;> have h1 := congrArg Complex.re h' <;>
    simp at h1 h <;> linarith [h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology

theorem base_ne_zero_of_pow_defined {u p : ℝ} (h : 0 < u ∨ u ≠ 0 ∧ ∃ k : ℤ, p = k) : u ≠ 0 := by
  rcases h with h | h; exacts [h.ne', h.1]

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_linear_ne_zero_of_two_lt_or_lt_neg_two : (∀ a, FieldInterpretation.real.lt a (-2) → ¬a = 0 ∧ ¬a + 1 = 0 ∧ ¬a + 2 = 0) ∧
    ∀ a, FieldInterpretation.real.lt 2 a → ¬a = 0 ∧ ¬a + -1 = 0 ∧ ¬a + -2 = 0 := by
  refine ⟨fun a (h : a < -2) => ⟨?_, ?_, ?_⟩, fun a (h : 2 < a) => ⟨?_, ?_, ?_⟩⟩ <;> intro h0 <;>
    linarith

end

section
open OSR.SymbolicDerivative OSR.Toolkit OSR OSR.Calculus Filter Topology
open Lean.Parser.Tactic

theorem intValue_neg_one_add_intCast (k : ℤ) : intValue? (-1 + (k : ℝ)) = some (k - 1) :=
  (intValue?_eq_some_iff _ _).2 (by push_cast; ring)

end

section
open OSR OSR.Calculus

def conditionFIsNonzero : Condition := .ne (.var "f") (.int 0)

end

section
open OSR OSR.Calculus Filter Topology

def sampleWithMNegativeTwo (hyper invcos : Bool) (k:String) : ℝ :=
  if k="m" then -2 else if k="d" then (if invcos then -1 else 1)
  else if k="e" then (if hyper then 1 else -1) else 1

theorem false_of_intValue_of_intValue_sub_half (x:ℝ) {j k:ℤ} (hj:intValue? x=some j)
    (hk:intValue? (x+ -(1/2))=some k) : False := by
  have P := (intValue?_eq_some_iff _ _).1 hj
  have H := (intValue?_eq_some_iff _ _).1 hk
  have e : (2:ℤ)*(j-k)=1 := by exact_mod_cast (show (2:ℝ)*((j:ℝ)-(k:ℝ))=1 by linarith)
  omega

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative OSR.Toolkit Filter Topology
open Lean.Parser.Tactic

theorem hasDerivAt_real_even_quadratic (d e t : ℝ) : HasDerivAt (fun w => d+e*w^2) (2*e*t) t := by
  apply ((((hasDerivAt_id' t).pow 2).const_mul e).const_add d).congr_deriv
  simp
  ring

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem complex_lt_iff (a b : ℂ) :
    FieldInterpretation.complex.lt a b ↔ a.im = 0 ∧ b.im = 0 ∧ a.re < b.re := Iff.rfl

end

section
open OSR OSR.Calculus

/-- CMP 1 of `arith1#power` for the real extension, at a positive base. -/
theorem real_extension_pow_eq_exp_mul_log {u : ℝ} (hu : 0 < u) (p : ℝ) :
    FractionalPower.PowerExtension.real.pow u p = Real.exp (p * Real.log u) := by
  change u ^ p = _
  rw [Real.rpow_def_of_pos hu, mul_comm]

/-- CMP 1 of `arith1#power` for the complex extension, at a nonzero base
(with the principal logarithm). -/
theorem complex_extension_pow_eq_exp_mul_log {u : ℂ} (hu : u ≠ 0) (p : ℂ) :
    FractionalPower.PowerExtension.complex.pow u p = Complex.exp (p * Complex.log u) := by
  change u ^ p = _
  rw [Complex.cpow_def_of_ne_zero hu, mul_comm]

end

section
open OSR OSR.Calculus OSR.SymbolicDerivative Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜}

theorem reduction_holds_of_constant_right_factor (C : DerivativeLaws I) (cs : List Condition) (H T K : Expr)
    (hk : "x" ∉ K.varList ∧ ∀ h ∈ ["I1"], h ∉ K.varList)
    (ok : ∀ env, Defined I env H → IsDifferentiable C "x" env H)
    (constant : ∀ env : String → 𝕜, (∀ c ∈ cs, c.Holds I env) → ∀ t,
      (Defined I (Function.update env "x" t) T → Defined I env K) ∧
      eval I (Function.update env "x" t) T = eval I env K) :
    ReductionHolds I "x" cs (.app2 .mul H T) (.app2 .mul K (.var "I1")) [("I1", H)] := by
  refine scaled_rewriting_holds_of_pointwise_eq C _ H K hk ?_
  intro env hcs t hF
  have h := hF.self_of_nhds
  rw [Defined] at h
  obtain ⟨hd, he⟩ := constant env hcs t
  exact ⟨hd h.2, ok _ h.1, h.1, by rw [eval, he, mul_comm]⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
theorem hasDerivAt_quadratic_trinomial (a b c t : 𝕜) :
    HasDerivAt (fun v => a + b * v + c * v ^ 2) (b + 2 * c * t) t := by
  convert (((hasDerivAt_id' t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c) using 1; ring

end

section
open OSR OSR.Calculus OSR.Toolkit OSR.IntegrationFindings Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem string_c_ne_x : ("c" : String) ≠ "x" := by decide

theorem string_n_ne_x : ("n" : String) ≠ "x" := by decide

end

end OSR.Toolkit

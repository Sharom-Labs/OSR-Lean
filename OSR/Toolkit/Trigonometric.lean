module

public import OSR.FractionalPower.Functions
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OSR.Toolkit.RubiProvenance
import OSR.LinearCombinationOfIntegrals
import OSR.Toolkit.General
import OSR.Toolkit.IntegerPowers
public import OSR.Toolkit.RuleApplicability

@[expose] public section
noncomputable section

/-! # Derivatives of the trigonometric functions, sample values, and rules with constant residual integrals -/

set_option linter.unusedSimpArgs false

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

/-- A scaled secant may vanish identically if the scale is zero. Its
logarithmic derivative still gives the derivative of every defined integer power. -/
theorem hasDerivAt_zpow_of_logarithmic_derivative {u : ℝ → ℝ} {t L : ℝ} (hu : HasDerivAt u (u t*L) t)
    (k : ℤ) (available : k < 0 → u t ≠ 0) :
    HasDerivAt (fun z => u z ^ k) ((k:ℝ)*u t^k*L) t := by
  by_cases hk : k=0
  · subst k
    simpa using (hasDerivAt_const t (1:ℝ))
  have reg : u t ≠ 0 ∨ 0≤k := by
    by_cases h : k<0
    · exact Or.inl (available h)
    · exact Or.inr (by omega)
  apply ((hasDerivAt_zpow k (u t) reg).comp t hu).congr_deriv
  have step := zpow_succ_eq_mul (u t) (k-1) (fun h => available (by omega))
  rw [sub_add_cancel] at step
  rw [step]
  ring

theorem hasDerivAt_const_mul_sec_comp {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t)
    (a : ℝ) (hc : Real.cos (u t) ≠ 0) :
    HasDerivAt (fun z => a * RealFunctions.sec (u z)) ((a*RealFunctions.sec (u t))*(f*Real.tan (u t))) t := by
  simp only [RealFunctions.sec, one_div]
  apply ((hu.cos.inv hc).const_mul a).congr_deriv
  rw [Real.tan_eq_sin_div_cos]
  field_simp [hc]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem exists_result_defined_of_one_integral_reduction_real (F G H : Expr) (cs : List Condition)
    (valid : ReductionHolds FieldInterpretation.real "x" cs F G [("I1",H)])
    (env : String → ℝ) (gs : ∀ c ∈ cs, c.Holds .real env) (t : ℝ)
    (source : ∀ᶠ v in 𝓝 t, Defined .real (Function.update env "x" v) F) :
    ∃ Φ, Defined .real (assignmentWithIntegralValues env ["I1"] Φ "x" t) G := by
  let k := eval .real (Function.update env "x" t) H
  refine ⟨fun _ v => k*v, ((valid env gs t source).2 _ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_singleton] at hi
  subst i
  simpa [k] using (hasDerivAt_id' t).const_mul k

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem hasDerivAt_const_mul_csc_comp {u : ℝ → ℝ} {t f : ℝ} (hu : HasDerivAt u f t) (a : ℝ)
    (hs : Real.sin (u t) ≠ 0) : HasDerivAt (fun z => a*RealFunctions.csc (u z))
      ((a*RealFunctions.csc (u t))*(-f*Real.cot (u t))) t := by
  simp only [RealFunctions.csc,one_div]
  apply ((hu.sin.inv hs).const_mul a).congr_deriv
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hs]

end

end OSR.Toolkit

namespace OSR.Toolkit

section
open OSR OSR.Calculus Filter Topology

theorem complex_sin_half_ne_zero : Complex.sin (1/2) ≠ 0 := by
  have h : 0 < Real.sin (1/2) := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem complex_sin_one_ne_zero : Complex.sin 1 ≠ 0 := by
  have h : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
  have e := Complex.ofReal_sin (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem complex_cos_half_ne_zero : Complex.cos (1/2) ≠ 0 := by
  have h : 0 < Real.cos (1/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos ((1/2):ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

theorem complex_cos_one_ne_zero : Complex.cos 1 ≠ 0 := by
  have h : 0 < Real.cos 1 := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have e := Complex.ofReal_cos (1:ℝ)
  norm_num only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div] at e
  rw [← e]
  exact_mod_cast h.ne'

def leftFactorOrZero : Expr → Expr
  | .app2 .mul a _ => a
  | _ => .int 0

theorem exists_result_defined_of_two_integral_reduction_real (I : FieldInterpretation ℝ) (F G H1 H2 : Expr) (cs : List Condition)
    (h : ReductionHolds I "x" cs F G [("I1",H1),("I2",H2)])
    (env : String → ℝ) (guards : ∀ g ∈ cs, g.Holds I env) (t : ℝ)
    (source : ∀ᶠ z in 𝓝 t, Defined I (Function.update env "x" z) F) :
    ∃ Φ, Defined I (assignmentWithIntegralValues env ["I1","I2"] Φ "x" t) G := by
  let Φ : String → ℝ → ℝ := fun k x => (if k="I1" then eval I (Function.update env "x" t) H1
    else eval I (Function.update env "x" t) H2) * x
  refine ⟨Φ,((h env guards t source).2 Φ ?_).1.self_of_nhds⟩
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> simpa [Φ] using (hasDerivAt_id' t).const_mul _


end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem hasDerivAt_fieldInterpretation_tan {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt I.tan ((I.cos u ^ 2)⁻¹) u := by
  have e : I.tan = fun v => I.sin v * (I.cos v)⁻¹ := funext C.tan_eq
  rw [e]
  refine ((C.sin u).fun_mul ((C.cos u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination C.sq u

theorem hasDerivAt_fieldInterpretation_cot {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .cot) (-(I.sin u ^ 2)⁻¹) u := by
  have e : I.fn .cot = fun v => I.cos v * (I.sin v)⁻¹ := funext C.cot_eq
  rw [e]
  refine ((C.cos u).fun_mul ((C.sin u).fun_inv h)).congr_deriv ?_
  field_simp
  linear_combination -C.sq u

theorem hasDerivAt_fieldInterpretation_sec {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.cos u ≠ 0) :
    HasDerivAt (I.fn .sec) (I.sin u * (I.cos u ^ 2)⁻¹) u := by
  have e : I.fn .sec = fun v => (I.cos v)⁻¹ := funext C.sec_eq
  rw [e]
  refine ((C.cos u).fun_inv h).congr_deriv ?_
  field_simp

theorem hasDerivAt_fieldInterpretation_csc {I : FieldInterpretation 𝕜} (C : TrigAndExpLaws I) {u : 𝕜} (h : I.sin u ≠ 0) :
    HasDerivAt (I.fn .csc) (-(I.cos u * (I.sin u ^ 2)⁻¹)) u := by
  have e : I.fn .csc = fun v => (I.sin v)⁻¹ := funext C.csc_eq
  rw [e]
  refine ((C.sin u).fun_inv h).congr_deriv ?_
  field_simp

end

section
open OSR OSR.Calculus Filter Topology

/-- Replacing a single residual integrand requires its domain and value at every
    admissible input. The consumer may choose any primitive for the residual. -/
theorem reduction_holds_of_equal_integrand {K : Type} [NontriviallyNormedField K] (I : FieldInterpretation K)
    (F H : OSR.Expr) (cs : List Condition)
    (step : ∀ env : String → K, OSR.Defined I env F → OSR.Defined I env H ∧ OSR.eval I env H = OSR.eval I env F) :
    ReductionHolds I "x" cs F (.var "I1") [("I1", H)] := by
  intro env _ t source
  refine ⟨?_, ?_⟩
  · intro j hj
    simp only [List.mem_singleton] at hj
    subst j
    filter_upwards [source] with v hv
    exact (step _ hv).1
  · intro Φ hΦ
    have d := hΦ ("I1", H) (by simp)
    rw [(step _ source.self_of_nhds).2] at d
    exact ⟨Eventually.of_forall fun _ => trivial, by simpa [OSR.eval, assignmentWithIntegralValues] using d⟩

theorem holds_const_mul_integral_add_const_mul_integral {K : Type} [NontriviallyNormedField K] {I : FieldInterpretation K}
    {cs : List Condition} (F H₁ H₂ K₁ K₂ : OSR.Expr)
    (hc1 : "x" ∉ K₁.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₁.varList)
    (hc2 : "x" ∉ K₂.varList ∧ ∀ h ∈ ["I1","I2"], h ∉ K₂.varList)
    (h : ∀ env : String → K, (∀ g ∈ cs, g.Holds I env) → ∀ t,
      OSR.Defined I (Function.update env "x" t) F →
      OSR.Defined I env K₁ ∧ OSR.Defined I env K₂ ∧
      OSR.Defined I (Function.update env "x" t) H₁ ∧ OSR.Defined I (Function.update env "x" t) H₂ ∧
      OSR.eval I (Function.update env "x" t) F =
        OSR.eval I env K₁ * OSR.eval I (Function.update env "x" t) H₁ +
        OSR.eval I env K₂ * OSR.eval I (Function.update env "x" t) H₂) :
    ReductionHolds I "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "I1")) (.app2 .mul K₂ (.var "I2")))
      [("I1",H₁),("I2",H₂)] := by
  apply SymbolicDerivative.two_integral_expansion_holds_with_definedness F H₁ H₂ K₁ K₂ hc1 hc2
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source.self_of_nhds
  exact ⟨k1,k2,source.mono fun w hw => (h env guards w hw).2.2.1,
    source.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_linear_exponents_ne_zero_of_order :
    (∀ a, FieldInterpretation.real.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, FieldInterpretation.real.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, FieldInterpretation.real.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, FieldInterpretation.real.lt 1 a → FieldInterpretation.real.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [FieldInterpretation.real]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · rcases h with h | h <;> linarith
  all_goals linarith

theorem complex_linear_exponents_ne_zero_of_order :
    (∀ a, FieldInterpretation.complex.lt a (-1) ∨ -1 = a → ¬2 * a + 1 = 0) ∧
      (∀ a, FieldInterpretation.complex.lt 2 a → ¬a + -1 = 0 ∧ ¬2 * a + -3 = 0) ∧
      (∀ a, FieldInterpretation.complex.lt a (-2⁻¹) → ¬2 * a + 1 = 0) ∧
      ∀ a b, FieldInterpretation.complex.lt 1 a → FieldInterpretation.complex.lt 0 b → ¬a + b + -1 = 0 := by
  simp only [FieldInterpretation.complex]
  refine ⟨fun a h h' => ?_, fun a h => ⟨fun h' => ?_, fun h' => ?_⟩, fun a h h' => ?_,
    fun a b h1 h2 h' => ?_⟩
  · have h3 := congrArg Complex.re h'
    rcases h with h | rfl
    · simp at h3 h
      linarith [h.1]
    · norm_num at h3
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    have h4 : ((-2⁻¹ : ℂ)).re = -2⁻¹ := by norm_num
    simp at h3 h h4
    linarith [h.1]
  · have h3 := congrArg Complex.re h'
    simp at h3 h1 h2
    linarith [h1.1, h2.1]

theorem real_root_sq_eq_and_hasDerivAt (u : ℝ) (_ : FieldInterpretation.real.rootDefined u 2)
    (h0 : FieldInterpretation.real.root u 2 ≠ 0) : FieldInterpretation.real.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => FieldInterpretation.real.root w 2) ((2 * FieldInterpretation.real.root u 2)⁻¹) u := by
  have hu : 0 < u := by
    by_contra hn; exact h0 (Real.sqrt_eq_zero_of_nonpos (not_lt.1 hn))
  exact ⟨Real.sq_sqrt hu.le, by simpa [FieldInterpretation.real] using Real.hasDerivAt_sqrt hu.ne'⟩

theorem complex_root_sq_eq_and_hasDerivAt (u : ℂ) (h : FieldInterpretation.complex.rootDefined u 2)
    (h0 : FieldInterpretation.complex.root u 2 ≠ 0) : FieldInterpretation.complex.root u 2 ^ 2 = u ∧
      HasDerivAt (fun w => FieldInterpretation.complex.root w 2) ((2 * FieldInterpretation.complex.root u 2)⁻¹) u := by
  have e2 (z : ℂ) : (z ^ ((2 : ℂ)⁻¹)) ^ 2 = z := by
    rw [← Complex.cpow_nat_mul]; simp
  have e (z : ℂ) : FieldInterpretation.complex.root z 2 = z ^ ((2 : ℂ)⁻¹) := by
    simp [FieldInterpretation.complex, ComplexFunctions.sqrt]
  simp only [e] at h0 ⊢
  have hu0 : u ≠ 0 := fun h' => h0 (by simp [h'])
  have hu : u ∈ Complex.slitPlane := h.2.resolve_right hu0
  refine ⟨e2 u, (((hasDerivAt_id u).cpow_const hu)).congr_deriv ?_⟩
  simp only [id]
  rw [Complex.cpow_sub _ _ hu0]
  have h2 := e2 u
  simp only [Complex.cpow_one]
  generalize u ^ ((2 : ℂ)⁻¹) = r at *
  field_simp
  rw [h2]

end

section
open OSR OSR.Calculus Filter Topology


end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem real_trig_derivatives : (∀ z, HasDerivAt FieldInterpretation.real.sin (FieldInterpretation.real.cos z) z) ∧
    (∀ z, HasDerivAt FieldInterpretation.real.cos (-FieldInterpretation.real.sin z) z) ∧
      ∀ z, FieldInterpretation.real.sin z ^ 2 + FieldInterpretation.real.cos z ^ 2 = 1 :=
  ⟨Real.hasDerivAt_sin, Real.hasDerivAt_cos, Real.sin_sq_add_cos_sq⟩

theorem complex_trig_derivatives : (∀ z, HasDerivAt FieldInterpretation.complex.sin (FieldInterpretation.complex.cos z) z) ∧
    (∀ z, HasDerivAt FieldInterpretation.complex.cos (-FieldInterpretation.complex.sin z) z) ∧
      ∀ z, FieldInterpretation.complex.sin z ^ 2 + FieldInterpretation.complex.cos z ^ 2 = 1 :=
  ⟨Complex.hasDerivAt_sin, Complex.hasDerivAt_cos, Complex.sin_sq_add_cos_sq⟩

theorem hasDerivAt_fieldInterpretation_sin_linear {I : FieldInterpretation 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.sin (a + b * v)) (I.cos (a + b * t) * b) t :=
  (trig.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem hasDerivAt_fieldInterpretation_cos_linear {I : FieldInterpretation 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1) (a b t : 𝕜) :
    HasDerivAt (fun v => I.cos (a + b * v)) (-I.sin (a + b * t) * b) t :=
  (trig.2.1 _).comp t ((((hasDerivAt_id' t).const_mul b).const_add a).congr_deriv (mul_one b))

theorem real_trig_quotients : (∀ z, FieldInterpretation.real.tan z = FieldInterpretation.real.sin z * (FieldInterpretation.real.cos z)⁻¹) ∧
    (∀ z, FieldInterpretation.real.fn .sec z = (FieldInterpretation.real.cos z)⁻¹) ∧
      (∀ z, FieldInterpretation.real.fn .csc z = (FieldInterpretation.real.sin z)⁻¹) ∧
      (∀ z, FieldInterpretation.real.cos z ≠ 0 → FieldInterpretation.real.fnDefined .sec z) ∧
      ∀ z, FieldInterpretation.real.tanDefined z → FieldInterpretation.real.cos z ≠ 0 :=
  ⟨fun z => by simpa [FieldInterpretation.real, div_eq_mul_inv] using Real.tan_eq_sin_div_cos z,
    fun z => by simp [FieldInterpretation.real, RealFunctions.sec, one_div], fun z => by simp
      [FieldInterpretation.real, RealFunctions.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem complex_trig_quotients :
    (∀ z, FieldInterpretation.complex.tan z = FieldInterpretation.complex.sin z * (FieldInterpretation.complex.cos z)⁻¹) ∧
    (∀ z, FieldInterpretation.complex.fn .sec z = (FieldInterpretation.complex.cos z)⁻¹) ∧
      (∀ z, FieldInterpretation.complex.fn .csc z = (FieldInterpretation.complex.sin z)⁻¹) ∧
      (∀ z, FieldInterpretation.complex.cos z ≠ 0 → FieldInterpretation.complex.fnDefined .sec z) ∧
      ∀ z, FieldInterpretation.complex.tanDefined z → FieldInterpretation.complex.cos z ≠ 0 :=
  ⟨fun z => by simpa [FieldInterpretation.complex, div_eq_mul_inv] using Complex.tan_eq_sin_div_cos z,
    fun z => by simp [FieldInterpretation.complex, ComplexFunctions.sec, one_div], fun z => by simp
      [FieldInterpretation.complex, ComplexFunctions.csc, one_div], fun _ h => h, fun _ h => h⟩

theorem hasDerivAt_fieldInterpretation_tan_linear {I : FieldInterpretation 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.tan z = I.sin z * (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.tan (a + b * v)) ((I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((hasDerivAt_fieldInterpretation_sin_linear trig a b t).mul ((hasDerivAt_fieldInterpretation_cos_linear trig a b t).fun_inv hc)).congr_deriv ?_
  have := trig.2.2 (a + b * t)
  field_simp
  linear_combination b * this

theorem hasDerivAt_fieldInterpretation_sec_linear {I : FieldInterpretation 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .sec z = (I.cos z)⁻¹) (a b t : 𝕜) (hc : I.cos (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .sec (a + b * v))
      (I.sin (a + b * t) * (I.cos (a + b * t) ^ 2)⁻¹ * b) t := by
  simp only [h]
  refine ((hasDerivAt_fieldInterpretation_cos_linear trig a b t).fun_inv hc).congr_deriv ?_
  field_simp

theorem hasDerivAt_fieldInterpretation_csc_linear {I : FieldInterpretation 𝕜} (trig : (∀ z, HasDerivAt I.sin (I.cos z) z) ∧
    (∀ z, HasDerivAt I.cos (-I.sin z) z) ∧ ∀ z, I.sin z ^ 2 + I.cos z ^ 2 = 1)
    (h : ∀ z, I.fn .csc z = (I.sin z)⁻¹) (a b t : 𝕜) (hs : I.sin (a + b * t) ≠ 0) :
    HasDerivAt (fun v => I.fn .csc (a + b * v))
      (-(I.cos (a + b * t) * (I.sin (a + b * t) ^ 2)⁻¹) * b) t := by
  simp only [h]
  refine ((hasDerivAt_fieldInterpretation_sin_linear trig a b t).fun_inv hs).congr_deriv ?_
  field_simp

theorem pow_defined_add_neg_three {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {u p : 𝕜} (h : P.powDefined u p) : P.powDefined u (p + -3) := by
  simpa using K.defined_add_int (-3) h

theorem pow_add_neg_three {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    {u : 𝕜} (p : 𝕜) (hu : u ≠ 0) : P.pow u (p + -3) = P.pow u p * (u ^ 3)⁻¹ := by
  have := K.pow_add_int u p (-3) hu
  simp only [Int.cast_neg, Int.cast_ofNat, zpow_neg] at this
  exact_mod_cast this

theorem hasDerivAt_real_fieldInterpretation_tan_linear (a b t : ℝ) (h : FieldInterpretation.real.tanDefined (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.real.tan (a + b * v))
      ((1 + FieldInterpretation.real.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_fieldInterpretation_tan_linear real_trig_derivatives real_trig_quotients.1 a b t h).congr_deriv ?_
  rw [real_trig_quotients.1]
  have h1 := real_trig_derivatives.2.2 (a + b * t)
  have h2 : FieldInterpretation.real.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem real_cot_eq_cos_mul_inv_sin (z : ℝ) :
    FieldInterpretation.real.fn .cot z = FieldInterpretation.real.cos z * (FieldInterpretation.real.sin z)⁻¹ := by
  simpa [FieldInterpretation.real, div_eq_mul_inv] using Real.cot_eq_cos_div_sin z

theorem real_csc_sq_eq_one_add_cot_sq (z : ℝ) (h : FieldInterpretation.real.fnDefined .csc z) :
    FieldInterpretation.real.fn .csc z ^ 2 = 1 + FieldInterpretation.real.fn .cot z ^ 2 := by
  rw [real_cot_eq_cos_mul_inv_sin, real_trig_quotients.2.2.1]
  have h1 := real_trig_derivatives.2.2 z
  have h2 : FieldInterpretation.real.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

theorem hasDerivAt_real_csc_linear_and_cot_linear (a b t : ℝ) (h : FieldInterpretation.real.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.real.fn .csc (a + b * v))
      (-(FieldInterpretation.real.fn .csc (a + b * t) * FieldInterpretation.real.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => FieldInterpretation.real.fn .cot (a + b * v))
      (-(FieldInterpretation.real.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : FieldInterpretation.real.sin (a + b * t) ≠ 0 := h
  have h1 := real_trig_derivatives.2.2 (a + b * t)
  constructor
  · refine (hasDerivAt_fieldInterpretation_csc_linear real_trig_derivatives real_trig_quotients.2.2.1 a b t h2).congr_deriv ?_
    rw [real_cot_eq_cos_mul_inv_sin, real_trig_quotients.2.2.1]
    field_simp
  · simp only [real_cot_eq_cos_mul_inv_sin]
    refine ((hasDerivAt_fieldInterpretation_cos_linear real_trig_derivatives a b t).mul
      ((hasDerivAt_fieldInterpretation_sin_linear real_trig_derivatives a b t).fun_inv h2)).congr_deriv ?_
    rw [real_trig_quotients.2.2.1]
    field_simp
    linear_combination -b * h1

theorem hasDerivAt_complex_fieldInterpretation_tan_linear (a b t : ℂ) (h : FieldInterpretation.complex.tanDefined (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.complex.tan (a + b * v))
      ((1 + FieldInterpretation.complex.tan (a + b * t) ^ 2) * b) t := by
  refine (hasDerivAt_fieldInterpretation_tan_linear complex_trig_derivatives complex_trig_quotients.1 a b t h).congr_deriv ?_
  rw [complex_trig_quotients.1]
  have h1 := complex_trig_derivatives.2.2 (a + b * t)
  have h2 : FieldInterpretation.complex.cos (a + b * t) ≠ 0 := h
  field_simp
  linear_combination -b * h1

theorem complex_cot_eq_cos_mul_inv_sin (z : ℂ) :
    FieldInterpretation.complex.fn .cot z = FieldInterpretation.complex.cos z * (FieldInterpretation.complex.sin z)⁻¹ := by
  simpa [FieldInterpretation.complex, div_eq_mul_inv] using Complex.cot_eq_cos_div_sin z

theorem complex_csc_sq_eq_one_add_cot_sq (z : ℂ) (h : FieldInterpretation.complex.fnDefined .csc z) :
    FieldInterpretation.complex.fn .csc z ^ 2 = 1 + FieldInterpretation.complex.fn .cot z ^ 2 := by
  rw [complex_cot_eq_cos_mul_inv_sin, complex_trig_quotients.2.2.1]
  have h1 := complex_trig_derivatives.2.2 z
  have h2 : FieldInterpretation.complex.sin z ≠ 0 := h
  field_simp
  linear_combination -h1

theorem hasDerivAt_complex_csc_linear_and_cot_linear (a b t : ℂ) (h : FieldInterpretation.complex.fnDefined .csc (a + b * t)) :
    HasDerivAt (fun v => FieldInterpretation.complex.fn .csc (a + b * v))
      (-(FieldInterpretation.complex.fn .csc (a + b * t) * FieldInterpretation.complex.fn .cot (a + b * t)) * b) t ∧
    HasDerivAt (fun v => FieldInterpretation.complex.fn .cot (a + b * v))
      (-(FieldInterpretation.complex.fn .csc (a + b * t) ^ 2) * b) t := by
  have h2 : FieldInterpretation.complex.sin (a + b * t) ≠ 0 := h
  have h1 := complex_trig_derivatives.2.2 (a + b * t)
  constructor
  · refine (hasDerivAt_fieldInterpretation_csc_linear complex_trig_derivatives complex_trig_quotients.2.2.1 a b t h2).congr_deriv ?_
    rw [complex_cot_eq_cos_mul_inv_sin, complex_trig_quotients.2.2.1]
    field_simp
  · simp only [complex_cot_eq_cos_mul_inv_sin]
    refine ((hasDerivAt_fieldInterpretation_cos_linear complex_trig_derivatives a b t).mul
      ((hasDerivAt_fieldInterpretation_sin_linear complex_trig_derivatives a b t).fun_inv h2)).congr_deriv ?_
    rw [complex_trig_quotients.2.2.1]
    field_simp
    linear_combination -b * h1

theorem real_half_ne_intCast (k : ℤ) (h : (2 : ℝ)⁻¹ = k) : False := by
  have h2 : (1 : ℝ) = ((2 * k : ℤ) : ℝ) := by push_cast; rw [← h]; norm_num
  have h3 : (1 : ℤ) = 2 * k := by exact_mod_cast h2
  omega

theorem real_sin_ne_zero_of_csc_defined (z : ℝ) (h : FieldInterpretation.real.fnDefined .csc z) : FieldInterpretation.real.sin z ≠ 0 := h

theorem complex_sin_ne_zero_of_csc_defined (z : ℂ) (h : FieldInterpretation.complex.fnDefined .csc z) :
    FieldInterpretation.complex.sin z ≠ 0 := h

end

section
open OSR OSR.Calculus Filter Topology
set_option maxHeartbeats 500000

theorem holds_real_const_mul_integral_add_const_mul_integral {cs : List Condition} (F H₁ H₂ K₁ K₂ : OSR.Expr)
    (hK₁ : "x" ∉ K₁.varList ∧ ∀ h ∈ ["osrIntegral1","osrIntegral2"], h ∉ K₁.varList)
    (hK₂ : "x" ∉ K₂.varList ∧ ∀ h ∈ ["osrIntegral1","osrIntegral2"], h ∉ K₂.varList)
    (h : ∀ env : String → ℝ, (∀ g ∈ cs, g.Holds FieldInterpretation.real env) → ∀ t,
      (∀ᶠ v in 𝓝 t, OSR.Defined FieldInterpretation.real (Function.update env "x" v) F) →
      OSR.Defined FieldInterpretation.real env K₁ ∧ OSR.Defined FieldInterpretation.real env K₂ ∧
      OSR.Defined FieldInterpretation.real (Function.update env "x" t) H₁ ∧ OSR.Defined FieldInterpretation.real (Function.update env "x" t) H₂ ∧
      OSR.eval FieldInterpretation.real (Function.update env "x" t) F =
        OSR.eval FieldInterpretation.real env K₁ * OSR.eval FieldInterpretation.real (Function.update env "x" t) H₁ +
        OSR.eval FieldInterpretation.real env K₂ * OSR.eval FieldInterpretation.real (Function.update env "x" t) H₂) :
    ReductionHolds FieldInterpretation.real "x" cs F
      (.app2 .add (.app2 .mul K₁ (.var "osrIntegral1")) (.app2 .mul K₂ (.var "osrIntegral2")))
      [("osrIntegral1",H₁),("osrIntegral2",H₂)] := by
  apply two_integral_expansion_holds_with_definedness F H₁ H₂ K₁ K₂ hK₁ hK₂
  intro env guards t source
  obtain ⟨k1,k2,_,_,eq⟩ := h env guards t source
  have nested := eventually_eventually_nhds.2 source
  exact ⟨k1,k2,nested.mono fun w hw => (h env guards w hw).2.2.1,
    nested.mono fun w hw => (h env guards w hw).2.2.2.1,eq⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

theorem real_trig_eventually_defined_and_continuousAt (c d t : ℝ) :
    (FieldInterpretation.real.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, FieldInterpretation.real.tanDefined (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.real.tan (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, FieldInterpretation.real.fnDefined .sec (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.real.fn .sec (c + d * x)) t) ∧
    (FieldInterpretation.real.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, FieldInterpretation.real.fnDefined .csc (c + d * x))
      ∧
      ContinuousAt (fun x => FieldInterpretation.real.fn .csc (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, FieldInterpretation.real.fnDefined .cot (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.real.fn .cot (c + d * x)) t) := by
  constructor <;> intro h
  · have h1 : ∀ᶠ x in 𝓝 t, FieldInterpretation.real.tanDefined (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_fieldInterpretation_cos_linear real_trig_derivatives c d t).continuousAt h
    exact ⟨h1, (hasDerivAt_real_fieldInterpretation_tan_linear c d t h).continuousAt, h1,
      (hasDerivAt_fieldInterpretation_sec_linear real_trig_derivatives real_trig_quotients.2.1 c d t h).continuousAt⟩
  · have h1 : ∀ᶠ x in 𝓝 t, FieldInterpretation.real.fnDefined .csc (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_fieldInterpretation_sin_linear real_trig_derivatives c d t).continuousAt h
    exact ⟨h1, (hasDerivAt_real_csc_linear_and_cot_linear c d t h).1.continuousAt, h1, (hasDerivAt_real_csc_linear_and_cot_linear c d t h).2.continuousAt⟩

theorem complex_trig_eventually_defined_and_continuousAt (c d t : ℂ) :
    (FieldInterpretation.complex.tanDefined (c + d * t) → (∀ᶠ x in 𝓝 t, FieldInterpretation.complex.tanDefined (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.complex.tan (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .sec (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.complex.fn .sec (c + d * x)) t) ∧
    (FieldInterpretation.complex.fnDefined .csc (c + d * t) → (∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .csc
      (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.complex.fn .csc (c + d * x)) t ∧
      (∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .cot (c + d * x)) ∧
      ContinuousAt (fun x => FieldInterpretation.complex.fn .cot (c + d * x)) t) := by
  constructor <;> intro h
  · have h1 : ∀ᶠ x in 𝓝 t, FieldInterpretation.complex.tanDefined (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_fieldInterpretation_cos_linear complex_trig_derivatives c d t).continuousAt h
    exact ⟨h1, (hasDerivAt_complex_fieldInterpretation_tan_linear c d t h).continuousAt, h1,
      (hasDerivAt_fieldInterpretation_sec_linear complex_trig_derivatives complex_trig_quotients.2.1 c d t h).continuousAt⟩
  · have h1 : ∀ᶠ x in 𝓝 t, FieldInterpretation.complex.fnDefined .csc (c + d * x) :=
      ContinuousAt.eventually_ne (hasDerivAt_fieldInterpretation_sin_linear complex_trig_derivatives c d t).continuousAt h
    exact ⟨h1, (hasDerivAt_complex_csc_linear_and_cot_linear c d t h).1.continuousAt, h1, (hasDerivAt_complex_csc_linear_and_cot_linear c d t h).2.continuousAt⟩

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem complex_half_ne_intCast (k : ℤ) (h : (2 : ℂ)⁻¹ = k) : False :=
  real_half_ne_intCast k (by have := congrArg Complex.re h; simpa using this)

end

section
open OSR OSR.Calculus OSR.Toolkit Filter Topology

theorem hasDerivAt_real_cot_linear {e f t : ℝ} (hs : Real.sin (e + f * t) ≠ 0) :
    HasDerivAt (fun w => Real.cot (e + f * w)) (-f / Real.sin (e + f * t) ^ 2) t := by
  have hL : HasDerivAt (fun w => e + f * w) f t := by
    simpa using ((hasDerivAt_id t).const_mul f).const_add e
  have h := ((Real.hasDerivAt_cos (e + f * t)).div (Real.hasDerivAt_sin (e + f * t)) hs).comp
    t hL
  have hf : (fun w => Real.cot (e + f * w)) =
      (Real.cos / Real.sin) ∘ fun w => e + f * w := by
    funext v; simp [Real.cot_eq_cos_div_sin]
  rw [hf]
  refine h.congr_deriv ?_
  have := Real.sin_sq_add_cos_sq (e + f * t)
  field_simp
  linear_combination -f * this

end

section
open OSR OSR.Calculus Filter Topology


end

end OSR.Toolkit

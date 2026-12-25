module

public import OSR.Toolkit.CarriedIntegrand
public import OSR.Toolkit.TrigUnknown
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Data.String.Basic
import OSR.Toolkit.SubstitutionRule

@[expose] public section

/-!
# Integrands of sin and cos with `y = γ T(a + k x)`

`substitutionHoldsForAllExponents_const_mul_apply_linear` proves `∫ F dx = κ (∫ H dy)[y = γ T(φ)]` for `φ = a + k x` and a
constant `γ ≠ 0` from facts at one point: where `F` is defined, `T` is an open map, and `F` is `H`
times `κ dy/dx`, written with `Carry`.

`Spot` holds the values at a point `v` and at `y`.  Its lemmas rewrite the parts of an integrand
in `sin` and `cos` that Rubi's rules use, with `δ y = T(φ)`: powers of `T(φ)`, polynomials in
the square of the other function, and an odd power of the other function, which gives the
derivative.
-/

namespace OSR.FractionalPower

open OSR OSR.Calculus Filter Topology

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {x N m n : String}
  {cs : List Condition} {F H R R' φ δe κe g : Expr} {env : String → 𝕜} {a k δ γ κ : 𝕜}

/-! ### The rule -/

/-- The values of the parts of a rule: `φ = a + k x`, `g = γ T(φ)`, and the constant factor `κ`. -/
structure TrigFunctionOfFrame (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (x N : String) (o : UnaryOperation)
    (φ g κe : Expr) (a k γ κ : 𝕜) : Prop where
  k_ne : k ≠ 0
  γ_ne : γ ≠ 0
  arg : ∀ E, AssignmentsAgreeExceptAt env E x N → DefinedWithPowers I P E φ ∧ evalWithPowers I P E φ = a + k * E x
  sub : ∀ E, AssignmentsAgreeExceptAt env E x N → (DefinedWithPowers I P E (.app1 o φ) → DefinedWithPowers I P E g) ∧
    evalWithPowers I P E g = γ * evalWithPowers I P E (.app1 o φ)
  factor : ConstantValue I P env x N κe κ

theorem substitutionHoldsForAllExponents_const_mul_apply_linear {o : UnaryOperation} {T : 𝕜 → 𝕜}
    (hT : ∀ E e, evalWithPowers I P E (.app1 o e) = T (evalWithPowers I P E e)) (hNx : N ≠ x)
    (h : ∀ env : String → 𝕜, (∀ c ∈ cs, ConditionHoldsWithPowers I P env c) → ∃ a k γ κ : 𝕜,
      TrigFunctionOfFrame I P env x N o φ g κe a k γ κ ∧
      ∀ v, DefinedWithPowers I P (Function.update env x v) F → ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
        IsOpenMapAt T (a + k * v) ∧ DefinedWithPowers I P (Function.update env x v) (.app1 o φ) ∧
        EqualValuesUpToFactor I P (κ * (τ * (k * γ))) (Function.update env x v)
          (Function.update env x (γ * T (a + k * v))) F H) :
    SubstitutionHoldsForAllExponents I P x cs F (.app2 .mul κe (.var N)) [(N, H)] [(N, g)] := by
  intro env hcs t hF
  obtain ⟨a, k, γ, κ, fr, h⟩ := h env hcs
  have hg : ∀ v, evalWithPowers I P (Function.update env x v) g = γ * T (a + k * v) := fun v => by
    rw [(fr.sub _ (.update v)).2, hT, (fr.arg _ (.update v)).2, Function.update_self]
  have hat : ∀ v, substitutedValueAtWithPowers I P env [(N, g)] x N v = γ * T (a + k * v) := fun v => by
    simpa [substitutedValueAtWithPowers] using hg v
  obtain ⟨τ, hd, ho, -, hc⟩ := h t hF.self_of_nhds
  have hFt := (hc hF.self_of_nhds).2
  have hl := hasStrictDerivAt_affine a k t
  have hs : ∀ y : 𝕜, HasStrictDerivAt (fun w => γ * w) γ y := fun y => by
    simpa using (hasStrictDerivAt_id y).const_mul γ
  have hdg : HasStrictDerivAt (fun v => γ * T (a + k * v)) (γ * (τ * k)) t :=
    (hd.comp t hl).const_mul γ
  have hopen : 𝓝 (γ * T (a + k * t)) ≤ map (fun v => γ * T (a + k * v)) (𝓝 t) := by
    rw [← (hs (T (a + k * t))).map_nhds_eq fr.γ_ne,
      show (fun v => γ * T (a + k * v)) = (fun w => γ * w) ∘ T ∘ fun v => a + k * v from rfl,
      ← map_map, ← map_map, hl.map_nhds_eq fr.k_ne]
    exact map_mono ho
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · obtain rfl : i = (N, H) := by simpa using hi
    refine ⟨hF.mono fun v hv g₁ h₁ => ?_, ?_⟩
    · obtain rfl : g = g₁ := by simpa using h₁
      exact (fr.sub _ (.update v)).1 (h v hv).choose_spec.2.2.1
    · simp only [hat]
      exact hopen (hF.mono fun v hv => ((h v hv).choose_spec.2.2.2 hv).1)
  · have hE : ∀ v, AssignmentsAgreeExceptAt env (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v) x N := fun v m h₁ h₂ => by
      simp [assignmentWithSubstitutedIntegralValuesWithPowers, h₁, h₂]
    refine ⟨.of_forall fun v => ⟨(fr.factor _ (hE v)).1, trivial⟩, ?_⟩
    have hΦ := hΦ (N, H) (by simp)
    simp only [hat] at hΦ
    have := (hΦ.comp t hdg.hasDerivAt).const_mul κ
    rw [hFt, show ∀ e : 𝕜, e * (κ * (τ * (k * γ))) = κ * (e * (γ * (τ * k))) from fun e => by ring]
    refine this.congr_of_eventuallyEq (.of_forall fun v => ?_)
    have hN : assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] [(N, g)] Φ x v N = Φ N (γ * T (a + k * v)) := by
      simp only [assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne hNx, List.mem_singleton, ite_true, hat]
    change evalWithPowers I P (assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] _ Φ x v) κe * assignmentWithSubstitutedIntegralValuesWithPowers I P env [N] _ Φ x v N = _
    rw [hN, (fr.factor _ (hE v)).2]
    rfl

/-- `g = T(φ) / δ`. -/
theorem TrigSubstitutionFrame.trig_function_over_delta (K : PowerDerivativeLaws I P) (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (o : UnaryOperation) :
    TrigFunctionOfFrame I P env x N o φ (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) κe a k δ⁻¹ κ :=
  ⟨fr.k_ne, inv_ne_zero fr.δ_ne, fr.arg, fun E hE =>
    ⟨fun h => ⟨h, ((fr.scale.inv K fr.δ_ne) E hE).1⟩, by
      rw [show evalWithPowers I P E (.app2 .mul (.app1 o φ) (.pow δe (.int (-1)))) =
        _ * evalWithPowers I P E (.pow δe (.int (-1))) from rfl, ((fr.scale.inv K fr.δ_ne) E hE).2,
        mul_comm]⟩, fr.factor⟩

/-! ### The parts of an integrand -/

/-- The values at `v` (assignment `A`) and at `y` (assignment `B`), where `δ y = t`. -/
structure SubstitutedVariableValue (I : FieldInterpretation 𝕜) (P : PowerExtension I) (A B : String → 𝕜) (x : String) (δe : Expr)
    (δ t : 𝕜) : Prop where
  off : ∀ m, m ≠ x → B m = A m
  δ_ne : δ ≠ 0
  scale : DefinedWithPowers I P B δe ∧ evalWithPowers I P B δe = δ
  y : δ * B x = t

theorem TrigSubstitutionFrame.substitutedVariableValue (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (v t : 𝕜) :
    SubstitutedVariableValue I P (Function.update env x v) (Function.update env x (δ⁻¹ * t)) x δe δ t where
  off m h := by rw [Function.update_of_ne h, Function.update_of_ne h]
  δ_ne := fr.δ_ne
  scale := fr.scale _ (.update _)
  y := by rw [Function.update_self, mul_inv_cancel_left₀ fr.δ_ne]

variable {A B : String → 𝕜} {t s c : 𝕜} {e e' d q : Expr}

theorem evalWithPowers_int_pow (K : PowerDerivativeLaws I P) (E : String → 𝕜) (e : Expr) (j : ℕ) :
    evalWithPowers I P E (.pow e (.int j)) = evalWithPowers I P E e ^ j := by
  simpa [evalWithPowers] using K.pow_int (evalWithPowers I P E e) j

theorem definedWithPowers_int_pow {E : String → 𝕜} (h : DefinedWithPowers I P E e) (j : ℕ) :
    DefinedWithPowers I P E (.pow e (.int j)) :=
  ⟨h, trivial, .inl ⟨rfl, j, by simpa [evalWithPowers] using I.toInt?_cast j,
    fun h => absurd h (by omega)⟩⟩

namespace SubstitutedVariableValue

variable (S : SubstitutedVariableValue I P A B x δe δ t)
include S

theorem var (h : m ≠ x) : EqualValues I P A B (.var m) (.var m) := .var (S.off m h)

/-- `T(φ) = δ y`. -/
theorem trig_eq_scaled_variable (hT : evalWithPowers I P A e = t) : EqualValues I P A B e (.app2 .mul δe (.var x)) := fun _ =>
  ⟨⟨S.scale.1, trivial⟩, by
    rw [hT, ← S.y, ← S.scale.2]
    rfl⟩

/-- `d T(φ) = (d δ) y`. -/
theorem scaled (hT : evalWithPowers I P A e = t) (hd : EqualValues I P A B d d) :
    EqualValues I P A B (.app2 .mul d e) (.app2 .mul (.app2 .mul d δe) (.var x)) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  refine ⟨⟨⟨h₁, S.scale.1⟩, trivial⟩, ?_⟩
  simp only [evalWithPowers, h₂, hT, ← S.y, S.scale.2]
  ring

/-- `d T(φ) ^ j = (d δ ^ j) y ^ j` for a numeral `j`. -/
theorem mul_trig_pow_eq_scaled_variable_pow (K : PowerDerivativeLaws I P) (hT : evalWithPowers I P A e = t) (hd : EqualValues I P A B d d) (j : ℕ) :
    EqualValues I P A B (.app2 .mul d (.pow e (.int j)))
      (.app2 .mul (.app2 .mul d (.pow δe (.int j))) (.pow (.var x) (.int j))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  refine ⟨⟨⟨h₁, definedWithPowers_int_pow S.scale.1 j⟩, definedWithPowers_int_pow (e := .var x) trivial j⟩, ?_⟩
  rw [show evalWithPowers I P B (.app2 .mul (.app2 .mul d (.pow δe (.int j))) (.pow (.var x) (.int j))) =
    evalWithPowers I P B d * evalWithPowers I P B (.pow δe (.int j)) * evalWithPowers I P B (.pow (.var x) (.int j)) from rfl,
    show evalWithPowers I P A (.app2 .mul d (.pow e (.int j))) = evalWithPowers I P A d * _ from rfl,
    evalWithPowers_int_pow K, evalWithPowers_int_pow K, evalWithPowers_int_pow K, h₂, hT, ← S.y, S.scale.2, mul_pow]
  simp only [evalWithPowers]
  ring

/-- `1 - δ² y²`. -/
theorem evalWithPowers_one_sub_sq_eq_cofactor_sq (K : PowerDerivativeLaws I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) :
    DefinedWithPowers I P B (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) ∧
      evalWithPowers I P B (.app2 .add (.int 1) (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2)))
        (.pow (.var x) (.int 2)))) = s ^ 2 := by
  refine ⟨⟨trivial, ⟨trivial, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, hs, ← S.y]
  ring

/-- `d + e S² = (d + e) - e δ² y²` for the other function `S`. -/
theorem add_mul_cofactor_sq_eq_quadratic (K : PowerDerivativeLaws I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalWithPowers I P A q = s)
    (hd : EqualValues I P A B d d) (he : EqualValues I P A B e e) :
    EqualValues I P A B (.app2 .add d (.app2 .mul e (.pow q (.int 2))))
      (.app2 .add (.app2 .add d e) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) e)
        (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := he h.2.1
  refine ⟨⟨⟨h₁, h₃⟩, ⟨⟨trivial, h₃⟩, definedWithPowers_square S.scale.1⟩, definedWithPowers_square trivial⟩, ?_⟩
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, Int.cast_neg, Int.cast_one, h₂, h₄, hS,
    hs, ← S.y]
  ring

/-- `d + e S⁴ = (d + e) - 2 e δ² y² + e δ⁴ y⁴` for the other function `S`. -/
theorem add_mul_cofactor_fourth_eq_quartic (K : PowerDerivativeLaws I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalWithPowers I P A q = s)
    (hd : EqualValues I P A B d d) (he : EqualValues I P A B e e) :
    EqualValues I P A B (.app2 .add d (.app2 .mul e (.pow q (.int 4))))
      (.app2 .add (.app2 .add (.app2 .add d e) (.app2 .mul (.app2 .mul (.app2 .mul
        (.app2 .mul (.int (-1)) (.int 2)) e) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
        (.app2 .mul (.app2 .mul e (.pow δe (.int 4))) (.pow (.var x) (.int 4)))) := fun h => by
  obtain ⟨h₁, h₂⟩ := hd h.1
  obtain ⟨h₃, h₄⟩ := he h.2.1
  refine ⟨⟨⟨⟨h₁, h₃⟩, ⟨⟨⟨trivial, trivial⟩, h₃⟩, definedWithPowers_square S.scale.1⟩,
    definedWithPowers_square trivial⟩, ⟨h₃, definedWithPowers_int_pow S.scale.1 4⟩, definedWithPowers_int_pow (e := .var x) trivial 4⟩, ?_⟩
  have p4 : ∀ u : 𝕜, P.pow u 4 = u ^ 4 := fun u => by simpa using K.pow_int u 4
  simp only [evalWithPowers, S.scale.2, Int.cast_ofNat, K.pow_two, p4, Int.cast_neg, Int.cast_one, h₂, h₄,
    hS, show s ^ 4 = (s ^ 2) ^ 2 by ring, hs, ← S.y]
  ring

omit S in
/-- A power with an integer parameter `m = j` as exponent. -/
theorem evalWithPowers_pow_integer_parameter (_ : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P) {j : ℤ} (hj : A m = j) (h : DefinedWithPowers I P A (.pow e (.var m))) :
    evalWithPowers I P A e ≠ 0 ∧ evalWithPowers I P A (.pow e (.var m)) = evalWithPowers I P A e ^ j := by
  obtain ⟨-, -, h | h⟩ := h
  · exact absurd h.1 (by simp [Expr.closed])
  · refine ⟨K.ne_zero _ _ h, ?_⟩
    rw [show evalWithPowers I P A (.pow e (.var m)) = P.pow (evalWithPowers I P A e) (A m) from rfl, hj, K.pow_int]

omit S in
/-- A power of `w` with an exponent of value `j`. -/
theorem pow_of_integer_exponent (_ : SubstitutedVariableValue I P A B x δe δ t) (K : PowerDerivativeLaws I P) {j : ℤ} {w : 𝕜} (hR : DefinedWithPowers I P B R ∧ evalWithPowers I P B R = w)
    (hw : w ≠ 0) (hd : DefinedWithPowers I P B d ∧ evalWithPowers I P B d = j) :
    DefinedWithPowers I P B (.pow R d) ∧ evalWithPowers I P B (.pow R d) = w ^ j := by
  refine ⟨⟨hR.1, hd.1, .inr ?_⟩, ?_⟩
  · rw [hR.2, hd.2]
    exact K.int_defined _ _ hw
  · rw [show evalWithPowers I P B (.pow R d) = P.pow (evalWithPowers I P B R) (evalWithPowers I P B d) from rfl, hR.2, hd.2,
      K.pow_int]

/-- `S ^ n = (1 - δ² y²) ^ (n / 2)` for an even `n` and the other function `S`. -/
theorem cofactor_even_pow_eq_one_sub_sq_pow (K : PowerDerivativeLaws I P) (hs : s ^ 2 = 1 + -1 * t ^ 2) (hS : evalWithPowers I P A q = s)
    {j : ℤ} (hn : A n = ((2 * j : ℤ) : 𝕜)) (hx : n ≠ x) :
    EqualValues I P A B (.pow q (.var n)) (.pow (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
      (.app2 .mul (.var n) (.pow (.int 2) (.int (-1))))) := fun h => by
  obtain ⟨h0, e⟩ := S.evalWithPowers_pow_integer_parameter K hn h
  rw [hS] at h0 e
  have := S.pow_of_integer_exponent K (d := .app2 .mul (.var n) (.pow (.int 2) (.int (-1)))) (j := j) (S.evalWithPowers_one_sub_sq_eq_cofactor_sq K hs)
    (pow_ne_zero 2 h0) ⟨⟨trivial, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], by
      simp [evalWithPowers]⟩⟩, by
      simp only [evalWithPowers, S.off n hx, hn, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
      push_cast
      field_simp⟩
  refine ⟨this.1, ?_⟩
  rw [this.2, e, zpow_mul]
  norm_cast

/-- `C ^ m = (1 - δ² y²) ^ ((m - 1) / 2) · C` for an odd `m`. -/
theorem odd (K : PowerDerivativeLaws I P) (hc : c ^ 2 = 1 + -1 * t ^ 2) (hC : evalWithPowers I P A q = c) {j : ℤ}
    (hm : A m = ((2 * j + 1 : ℤ) : 𝕜)) (hx : m ≠ x) :
    EqualValuesUpToFactor I P c A B (.pow q (.var m)) (.pow (.app2 .add (.int 1) (.app2 .mul
      (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2)))) (halfPred m)) :=
  fun h => by
  obtain ⟨h0, e⟩ := S.evalWithPowers_pow_integer_parameter K hm h
  rw [hC] at h0 e
  have := S.pow_of_integer_exponent K (d := halfPred m) (j := j) (S.evalWithPowers_one_sub_sq_eq_cofactor_sq K hc) (pow_ne_zero 2 h0)
    (ConstantValue.halfPred (N := x) K hx hx hm B fun m' h' _ => S.off m' h')
  exact ⟨this.1, by rw [this.2, e, zpow_two_mul_add_one_eq]⟩

/-- `tan ^ m · R = y ^ m R' / (1 - δ² y²) ^ ((m + 1) / 2) · δ ^ m C` for an odd `m`. -/
theorem ratio_odd_pow_mul_up_to_factor (K : PowerDerivativeLaws I P) (hc : c ^ 2 = 1 + -1 * t ^ 2)
    (hC : evalWithPowers I P A q = t * c⁻¹) (hc0 : c ≠ 0) {j : ℤ} (hm : A m = ((2 * j + 1 : ℤ) : 𝕜))
    (hx : m ≠ x) (hR : EqualValues I P A B R R') :
    EqualValuesUpToFactor I P (δ ^ (2 * j + 1) * c) A B (.app2 .mul (.pow q (.var m)) R)
      (.app2 .mul (.app2 .mul (.pow (.var x) (.var m)) R') (.pow (.pow (.app2 .add (.int 1)
        (.app2 .mul (.app2 .mul (.int (-1)) (.pow δe (.int 2))) (.pow (.var x) (.int 2))))
        (.app2 .mul (.app2 .add (.var m) (.int 1)) (.pow (.int 2) (.int (-1))))) (.int (-1)))) :=
  fun h => by
  obtain ⟨h0, e⟩ := S.evalWithPowers_pow_integer_parameter K hm h.1
  obtain ⟨dR, eR⟩ := hR h.2
  rw [hC] at h0 e
  have ht : t ≠ 0 := left_ne_zero_of_mul h0
  have hy : B x ≠ 0 := right_ne_zero_of_mul (S.y ▸ ht)
  have hδ := S.δ_ne
  have q1 := S.pow_of_integer_exponent K (R := .var x) (d := .var m) ⟨trivial, rfl⟩ hy
    ⟨trivial, (S.off m hx).trans hm⟩
  have q2 := S.pow_of_integer_exponent K (d := .app2 .mul (.app2 .add (.var m) (.int 1))
    (.pow (.int 2) (.int (-1)))) (j := j + 1) (S.evalWithPowers_one_sub_sq_eq_cofactor_sq K hc) (pow_ne_zero 2 hc0)
    ⟨⟨⟨trivial, trivial⟩, trivial, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], by
      simp [evalWithPowers]⟩⟩, by
      simp only [evalWithPowers, S.off m hx, hm, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat]
      push_cast
      field_simp
      ring⟩
  have hq := zpow_ne_zero (j + 1) (pow_ne_zero 2 hc0)
  refine ⟨⟨⟨q1.1, dR⟩, q2.1, trivial, .inl ⟨rfl, -1, by simp [evalWithPowers], fun _ => q2.2 ▸ hq⟩⟩, ?_⟩
  rw [show evalWithPowers I P A (.app2 .mul (.pow q (.var m)) R) = _ * evalWithPowers I P A R from rfl,
    show ∀ X Y Z, evalWithPowers I P B (.app2 .mul (.app2 .mul X Y) (.pow Z (.int (-1)))) =
      evalWithPowers I P B X * evalWithPowers I P B Y * P.pow (evalWithPowers I P B Z) ((-1 : ℤ) : 𝕜) from fun _ _ _ => rfl,
    q1.2, q2.2, eR, e, Int.cast_neg, Int.cast_one, K.pow_neg_one, ← S.y, mul_zpow, mul_zpow,
    inv_zpow, zpow_two_mul_add_one_eq (c := c), zpow_add_one₀ (pow_ne_zero 2 hc0)]
  have h1 := zpow_ne_zero j (pow_ne_zero 2 hc0)
  field_simp
  simp only [evalWithPowers]
  ring

end SubstitutedVariableValue

/-- `n = 2 j`, if `n / 2` is an integer `j`. -/
theorem exists_even_int_eq_parameter (K : PowerDerivativeLaws I P)
    (h : ConditionHoldsWithPowers I P env (.int (.app2 .mul (.var n) (.pow (.int 2) (.int (-1)))))) :
    ∃ j : ℤ, env n = ((2 * j : ℤ) : 𝕜) := by
  obtain ⟨-, j, hj⟩ := h
  refine ⟨j, ?_⟩
  have := (I.toInt?_eq _ _).1 hj
  simp only [evalWithPowers, Int.cast_neg, Int.cast_one, K.pow_neg_one, Int.cast_ofNat] at this
  push_cast
  rw [← this]
  field_simp

/-- `w ^ (m + 1)` for an integer `m`. -/
theorem ConstantValue.pow_succ (K : PowerDerivativeLaws I P) {w : 𝕜} (h : ConstantValue I P env x N e w) (h0 : w ≠ 0)
    {j : ℤ} (h₁ : m ≠ x) (h₂ : m ≠ N) (hm : env m = j) :
    ConstantValue I P env x N (.pow e (.app2 .add (.var m) (.int 1))) (w ^ j * w) := fun E hE => by
  have e1 : evalWithPowers I P E (.app2 .add (.var m) (.int 1)) = ((j + 1 : ℤ) : 𝕜) := by
    simp only [evalWithPowers, hE m h₁ h₂, hm]
    push_cast
    ring
  refine ⟨⟨(h E hE).1, ⟨trivial, trivial⟩, .inr ?_⟩, ?_⟩
  · rw [(h E hE).2, e1]
    exact K.int_defined _ _ h0
  · rw [show evalWithPowers I P E (.pow e (.app2 .add (.var m) (.int 1))) =
      P.pow (evalWithPowers I P E e) (evalWithPowers I P E (.app2 .add (.var m) (.int 1))) from rfl, (h E hE).2, e1,
      K.pow_int, zpow_add_one₀ h0]

/-! ### The rules with sin and cos -/

variable {o o₂ : UnaryOperation} {T C : 𝕜 → 𝕜} {σ w : 𝕜}

/-- A rule holds if `C(φ) ≠ 0` wherever `F` is defined, and `F` carries `r C(φ)`. -/
theorem TrigSubstitutionFrame.exists_strict_deriv_and_equalValues_of_cofactor_derivative (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (r : 𝕜)
    (hS : HasCofactorDerivative T C σ 1 (-1)) (hκ : κ * σ * k = δ * r)
    (hd : ∀ E, DefinedWithPowers I P E φ → DefinedWithPowers I P E (.app1 o φ))
    (h : ∀ v, DefinedWithPowers I P (Function.update env x v) F → C (a + k * v) ≠ 0 ∧
      (SubstitutedVariableValue I P (Function.update env x v) (Function.update env x (δ⁻¹ * T (a + k * v))) x δe δ
        (T (a + k * v)) → evalWithPowers I P (Function.update env x v) φ = a + k * v →
        EqualValuesUpToFactor I P (r * C (a + k * v)) (Function.update env x v)
          (Function.update env x (δ⁻¹ * T (a + k * v))) F H)) (v : 𝕜)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : ∃ τ, HasStrictDerivAt T τ (a + k * v) ∧
      IsOpenMapAt T (a + k * v) ∧ DefinedWithPowers I P (Function.update env x v) (.app1 o φ) ∧
      EqualValuesUpToFactor I P (κ * (τ * (k * δ⁻¹))) (Function.update env x v)
        (Function.update env x (δ⁻¹ * T (a + k * v))) F H := by
  obtain ⟨hc, hc'⟩ := h v hF
  have hφ := fr.arg _ (.update v)
  rw [Function.update_self] at hφ
  refine ⟨_, hS.deriv _, hS.isOpenMapAt_of_cofactor_ne_zero hc, hd _ hφ.1, ?_⟩
  have : κ * (σ * C (a + k * v) * (k * δ⁻¹)) = r * C (a + k * v) := by
    have := fr.δ_ne
    rw [show κ * (σ * C (a + k * v) * (k * δ⁻¹)) = κ * σ * k * C (a + k * v) * δ⁻¹ by ring, hκ]
    field_simp
  rw [this]
  exact hc' (fr.substitutedVariableValue v _) hφ.2

/-- A power of `G(φ)` with a parameter as exponent is defined in `F`. -/
theorem TrigSubstitutionFrame.ne_zero_of_trig_pow_occurs (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (K : PowerDerivativeLaws I P)
    {G : 𝕜 → 𝕜} (hG : ∀ E e, evalWithPowers I P E (.app1 o₂ e) = G (evalWithPowers I P E e)) (m : String) {v : 𝕜}
    (ho : (Expr.pow (.app1 o₂ φ) (.var m)).occurs F = true)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : G (a + k * v) ≠ 0 := by
  obtain ⟨-, -, h | h⟩ := (definedWithPowers_of_occurs rfl F ho).1 hF
  · exact absurd h.1 (by simp [Expr.closed])
  · have := K.ne_zero _ _ h
    rwa [hG, (fr.arg _ (.update v)).2, Function.update_self] at this

/-- `tan φ` is defined in `F`. -/
theorem TrigSubstitutionFrame.cos_ne_zero_of_tan_occurs (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (A : TrigAndExpLaws I) {v : 𝕜}
    (ho : (Expr.app1 .tan φ).occurs F = true)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : I.cos (a + k * v) ≠ 0 := by
  have := A.tan_ne _ ((definedWithPowers_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

/-- `cot φ` is defined in `F`. -/
theorem TrigSubstitutionFrame.sin_ne_zero_of_cot_occurs (fr : TrigSubstitutionFrame I P env x N φ δe κe a k δ κ) (A : TrigAndExpLaws I) {v : 𝕜}
    (ho : (Expr.app1 .cot φ).occurs F = true)
    (hF : DefinedWithPowers I P (Function.update env x v) F) : I.sin (a + k * v) ≠ 0 := by
  have := A.cot_ne _ ((definedWithPowers_of_occurs rfl F ho).1 hF).2
  rwa [(fr.arg _ (.update v)).2, Function.update_self] at this

end OSR.FractionalPower

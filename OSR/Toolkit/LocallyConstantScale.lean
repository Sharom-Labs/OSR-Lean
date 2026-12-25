module

public import OSR.Toolkit.LocallyConstantFactor
import Mathlib.Data.String.Basic
import Mathlib.Tactic.Linter.Style
import OSR.Toolkit.LogarithmicDerivative

@[expose] public section

/-!
# Locally constant factors: a constant taken out of a base

`(a + b x) ^ m` becomes `(1 + b x / a) ^ m`, with a quotient of powers in front of the new integral.
In general `u = c v` with a constant `c`, and `u ^ m` becomes `v ^ m`.  Over ℝ this holds where
`c ^ m` has a value; over ℂ it holds where `v` is off its branch cut, and there the quotient of
`u ^ m` and `v ^ m` is locally constant, but not always `c ^ m` (`PowerOfProductSplitLaws`).

* `PowerOfProductSplitLaws.rule_parts`: the factor `c ^ k u ^ (m - k) / v ^ (m - k)`;
* `PowerOfProductSplitLaws.rule_parts_inv`: the factor `u ^ (m - k) / (s ^ k v ^ (m - k))` with `s c = 1`;
* `PowerOfProductSplitLaws.rule_quotient`: the factor `u ^ m / v ^ m`.
-/

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

mutual

/-- The factors of an expression, also of a denominator, without the factors `1`. -/
def factorsOfProductAndQuotient : Expr → List Expr
  | .app2 .mul a b => factorsOfProductAndQuotient a ++ factorsOfProductAndQuotient b
  | .pow a (.int (-1)) => factorsOfInverse a
  | .int 1 => []
  | e => [e]

/-- The factors of `e⁻¹`. -/
def factorsOfInverse : Expr → List Expr
  | .app2 .mul a b => factorsOfInverse a ++ factorsOfInverse b
  | .int 1 => []
  | e => [.pow e (.int (-1))]

end

section

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem factorsOfInverse_prod_and_defined (ρ : String → 𝕜) (e : Expr) :
    exprValue I P ρ (.pow e (.int (-1))) = ((factorsOfInverse e).map (exprValue I P ρ)).prod ∧
      (TermIsDefined I P ρ (.pow e (.int (-1))) ↔ ∀ a ∈ factorsOfInverse e, TermIsDefined I P ρ a) := by
  fun_induction factorsOfInverse e with
  | case1 a b iha ihb =>
    rw [List.map_append, List.prod_append, ← iha.1, ← ihb.1]
    simp only [List.mem_append, or_imp, forall_and, ← iha.2, ← ihb.2]
    refine ⟨by simp [exprValue, mul_comm], by simp [TermIsDefined, exprValue]; tauto⟩
  | case2 => simp [exprValue, TermIsDefined]
  | case3 e _ _ => simp

theorem factorsOfProductAndQuotient_prod_and_defined (ρ : String → 𝕜) (e : Expr) :
    exprValue I P ρ e = ((factorsOfProductAndQuotient e).map (exprValue I P ρ)).prod ∧ (TermIsDefined I P ρ e ↔ ∀ a ∈ factorsOfProductAndQuotient e, TermIsDefined I P ρ a) := by
  fun_induction factorsOfProductAndQuotient e with
  | case1 a b iha ihb =>
    rw [List.map_append, List.prod_append, ← iha.1, ← ihb.1]
    simp only [List.mem_append, or_imp, forall_and, ← iha.2, ← ihb.2]
    exact ⟨rfl, Iff.rfl⟩
  | case2 a => exact factorsOfInverse_prod_and_defined ρ a
  | case3 => simp [exprValue, TermIsDefined]
  | case4 e _ _ _ => simp

end

section

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- **A locally constant factor**, as `InterpretationLaws.reductionHolds_of_locally_constant_factor`, for the integrand `G`: it is `F` where
more is asked of `x`. -/
theorem InterpretationLaws.reductionHolds_of_locally_constant_factor_and_quotients (L : InterpretationLaws I P) {cs : List Condition} {F G C H : Expr} {n : String}
    (Fs Hs As Bs : List Expr) (hF : (factorsOfProductAndQuotient F).Perm (Fs ++ As)) (hH : (factorsOfProductAndQuotient H).Perm (Hs ++ Bs))
    (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hG : ∀ ρ : String → 𝕜, TermIsDefined I P ρ G → TermIsDefined I P ρ F ∧ exprValue I P ρ G = exprValue I P ρ F)
    (hAB : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      SameFactors I P (Function.update env "x" x) As Bs)
    (h : ∀ env : String → 𝕜, AllConditionsHold I P env cs → ∀ x : 𝕜,
      (∀ᶠ v in 𝓝 x, TermIsDefined I P (Function.update env "x" v) G) →
        (∀ a ∈ Hs, TermIsDefined I P (Function.update env "x" x) a) ∧
          TermIsDefined I P (Function.update env "x" x) C ∧
          HasDerivAt (fun v => exprValue I P (Function.update env "x" v) C) 0 x ∧
          exprValue I P (Function.update env "x" x) C *
              (Hs.map (exprValue I P (Function.update env "x" x))).prod =
            (Fs.map (exprValue I P (Function.update env "x" x))).prod) :
    ReductionHoldsForAllExponents I P "x" cs G (.app2 .mul C (.var n)) [(n, H)] := by
  refine L.reduction_holds_of_factor_derivative_zero hn fun env hc x hx => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h env hc x hx
  obtain ⟨hf, hv⟩ := hG _ hx.self_of_nhds
  have h5 := (factorsOfProductAndQuotient_prod_and_defined _ _).2.1 hf
  obtain ⟨h6, h7⟩ := (hAB env hc x).defined_and_prod_eq fun a ha =>
    h5 a (hF.mem_iff.2 (List.mem_append_right _ ha))
  refine ⟨⟨(factorsOfProductAndQuotient_prod_and_defined _ _).2.2 fun a ha => ?_, trivial⟩, h2, h3, ?_⟩
  · rcases List.mem_append.1 (hH.mem_iff.1 ha) with ha | ha
    · exact h1 a ha
    · exact h6 a ha
  · rw [hv, (factorsOfProductAndQuotient_prod_and_defined _ H).1, (factorsOfProductAndQuotient_prod_and_defined _ F).1, (hH.map _).prod_eq, (hF.map _).prod_eq,
      List.map_append, List.map_append, List.prod_append, List.prod_append, ← mul_assoc, h4, h7]

/-! ### `(c v) ^ (m + j) = ω c ^ j v ^ (m + j)` -/

variable (P) in
/-- What `u ^ m` has to do with `v ^ m` where `u = c v`: the quotient `ω` is locally constant.  Over
ℝ this needs that `c ^ m` has a value: `m` is an integer, or `ln c` has a value (`c > 0`).  Over ℂ
it needs that `v` is continuous and off its branch cut (`Cont`, `AssignmentsAgreeExceptAt`). -/
structure PowerOfProductSplitLaws where
  Cont : Prop
  Off : 𝕜 → Prop
  split : ∀ {u v : 𝕜 → 𝕜} {c m x : 𝕜}, (Cont → ContinuousAt v x) → c ≠ 0 →
    ((∃ k : ℤ, m = k) ∨ I.lnDefined c) →
    (∀ᶠ y in 𝓝 x, u y = c * v y ∧ P.powDefined (u y) m ∧ Off (v y)) →
      ∃ ω : 𝕜, ω ≠ 0 ∧ ∀ᶠ y in 𝓝 x, P.powDefined (v y) m ∧ ∀ j : ℤ,
        P.pow (u y) (m + j) = ω * c ^ j * P.pow (v y) (m + j)

/-- Over ℝ, `ω = c ^ m`. -/
def PowerOfProductSplitLaws.ofMonomial (Mo : MonomialLaws I P) (L : InterpretationLaws I P)
    (hl : ∀ c m : 𝕜, I.lnDefined c → P.powDefined c m) : PowerOfProductSplitLaws P where
  Cont := False
  Off _ := True
  split {u v c m x} _ c0 hc h := by
    have hc : P.powDefined c m :=
      hc.elim (fun ⟨k, hk⟩ => hk ▸ L.pow.int_defined _ _ c0) (hl c m)
    refine ⟨P.pow c m, L.alg.ne_zero _ _ hc, h.mono fun y ⟨h1, h2, _⟩ => ?_⟩
    have e : v y = u y * c⁻¹ := by rw [h1]; field_simp
    have d : P.powDefined (v y) m := e ▸ (Mo.mul ⟨h2, rfl⟩ (Mo.inv ⟨hc, rfl⟩)).1
    refine ⟨d, fun j => ?_⟩
    rw [h1, ← L.pow.pow_add_int _ _ j c0]
    exact (Mo.mul ⟨L.pow.shift_defined _ _ j hc, rfl⟩ ⟨L.pow.shift_defined _ _ j d, rfl⟩).2

end

/-- Two logarithms of the same number that are close to each other are equal. -/
theorem eq_of_exp_eq_of_norm_sub_lt_one {a b : ℂ} (h : Complex.exp a = Complex.exp b) (hn : ‖a - b‖ < 1) : a = b := by
  obtain ⟨n, hn'⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : ‖a - b‖ = |(n : ℝ)| * (2 * Real.pi) := by
    rw [hn', add_sub_cancel_left, norm_mul, Complex.norm_intCast]
    simp [abs_of_pos Real.pi_pos]
  have h2 : n = 0 := by
    by_contra h0
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    nlinarith [Real.two_le_pi]
  rw [hn', h2]
  simp

/-- Off the branch cut of `v`, over ℂ. -/
def PowerOfProductSplitLaws.complex (E : HeadInterpretation ℂ) : PowerOfProductSplitLaws (PowerExtension.complexWithHeads E) where
  Cont := True
  Off v := v ∈ Complex.slitPlane
  split {u v c m x} hcont c0 _ h := by
    have hv := hcont trivial
    by_cases hm : ∃ k : ℤ, m = k
    · obtain ⟨k, rfl⟩ := hm
      refine ⟨c ^ k, zpow_ne_zero _ c0, h.mono fun y ⟨h1, _, h3⟩ => ⟨.inl h3, fun j => ?_⟩⟩
      show (u y) ^ _ = c ^ k * c ^ j * (v y) ^ _
      rw [← Int.cast_add, Complex.cpow_intCast, Complex.cpow_intCast, h1, mul_zpow,
        zpow_add₀ c0]
    have slit : ∀ {z : ℂ}, (PowerExtension.complexWithHeads E).powDefined z m → z ∈ Complex.slitPlane :=
      fun hz => hz.resolve_right fun h => hm h.2
    have hx := h.self_of_nhds
    let D : ℂ → ℂ := fun y => Complex.log (u y) - Complex.log (v y)
    have hu : ContinuousAt u x := (hv.const_mul c).congr (h.mono fun y h => h.1.symm)
    have hD : ContinuousAt D x := (hu.clog (slit hx.2.1)).sub (hv.clog hx.2.2)
    have e1 : ∀ y, u y = c * v y → v y ≠ 0 → Complex.exp (D y) = c := fun y h1 h2 => by
      simp only [D]
      rw [Complex.exp_sub, Complex.exp_log (h1 ▸ mul_ne_zero c0 h2), Complex.exp_log h2, h1]
      field_simp
    have e0 := e1 x hx.1 (Complex.slitPlane_ne_zero hx.2.2)
    refine ⟨Complex.exp (D x * m), Complex.exp_ne_zero _, ?_⟩
    filter_upwards [h, hD.eventually (Metric.ball_mem_nhds (D x) one_pos)] with y hy hd
    have v0 := Complex.slitPlane_ne_zero hy.2.2
    have u0 := Complex.slitPlane_ne_zero (slit hy.2.1)
    have e : D y = D x :=
      eq_of_exp_eq_of_norm_sub_lt_one ((e1 y hy.1 v0).trans e0.symm) (by simpa [dist_eq_norm] using hd)
    refine ⟨.inl hy.2.2, fun j => ?_⟩
    show (u y) ^ _ = _ * c ^ j * (v y) ^ _
    rw [Complex.cpow_def_of_ne_zero u0, Complex.cpow_def_of_ne_zero v0]
    have e2 : Complex.exp (D x * j) = c ^ j := by rw [mul_comm, Complex.exp_int_mul, e0]
    rw [← e2, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [← e]
    simp only [D]
    ring

section

variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- `u ^ q / v ^ q` and its variants, for `q = m + j`: they are locally constant. -/
theorem PowerOfProductSplitLaws.eventually_const_shifted_pow_quotient (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {u v : 𝕜 → 𝕜} {c m x : 𝕜}
    (hv : S.Cont → ContinuousAt v x) (c0 : c ≠ 0) (hc : (∃ k : ℤ, m = k) ∨ I.lnDefined c)
    (h : ∀ᶠ y in 𝓝 x, u y = c * v y ∧ P.powDefined (u y) m ∧ S.Off (v y)) (j : ℤ) :
    P.powDefined (u x) (m + j) ∧ P.powDefined (v x) m ∧ P.powDefined (v x) (m + j) ∧
      P.pow (v x) (m + j) ≠ 0 ∧ ∃ C : 𝕜, (∀ᶠ y in 𝓝 x, P.powDefined (v y) m ∧
        P.pow (u y) (m + j) * (P.pow (v y) (m + j))⁻¹ = C) ∧
        c ^ (-j) * C * P.pow (v x) m = P.pow (u x) m := by
  obtain ⟨ω, h0, hω⟩ := S.split hv c0 hc h
  obtain ⟨d, e⟩ := hω.self_of_nhds
  have d2 := L.pow.shift_defined _ _ j d
  refine ⟨L.pow.shift_defined _ _ j h.self_of_nhds.2.1, d, d2, L.alg.ne_zero _ _ d2,
    ω * c ^ j, hω.mono fun y ⟨h1, h2⟩ => ⟨h1, ?_⟩, ?_⟩
  · have := L.alg.ne_zero _ _ (L.pow.shift_defined _ _ j h1)
    rw [h2 j]
    field_simp
  · have h3 := e 0
    simp only [Int.cast_zero, add_zero, zpow_zero, mul_one] at h3
    rw [h3, zpow_neg]
    have := zpow_ne_zero j c0
    field_simp

/-- `c ≠ 0`, and `m` is an integer or `ln c` has a value. -/
def checkNonzeroConstantWithPower (cs : List Condition) (c m : Expr) : Bool :=
  hasCondition cs (.ne c (.int 0)) && hasCondition cs (.or (.int m) (.defined (.app1 .ln c)))

theorem checkNonzeroConstantWithPower.ne_zero_and_int_or_lnDefined {cs : List Condition} {c m : Expr} (h : checkNonzeroConstantWithPower cs c m = true) (L : InterpretationLaws I P)
    {env : String → 𝕜} (hc : AllConditionsHold I P env cs) :
    TermIsDefined I P env c ∧ exprValue I P env c ≠ 0 ∧
      ((∃ k : ℤ, exprValue I P env m = k) ∨ I.lnDefined (exprValue I P env c)) := by
  simp only [checkNonzeroConstantWithPower, Bool.and_eq_true] at h
  have h1 := hc.conditionHolds_of_contains_condition h.1
  refine ⟨h1.1, by simpa [exprValue] using h1.2.2, (hc.conditionHolds_of_contains_condition h.2).imp (·.2) fun h => ?_⟩
  exact ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h).2

/-- What the rules below ask of the terms of a rule: `u ^ m` is a factor of `F`, `H` has the factor
`v ^ m` instead, and `c` is a constant as `PowerOfProductSplitLaws` asks. -/
def splitCheck (cs : List Condition) (F H u v c m : Expr) (ts : List (String × Expr)) : Bool :=
  let a : Expr := .pow u m
  allSubstitutionsAreConditions cs ts && expressionIsMember a (factorsOfProductAndQuotient F) && !m.closed && containsNoIntegral ["x"] m && containsNoIntegral ["x"] c &&
    samePerm (factorsOfProductAndQuotient H) (.pow v m :: (factorsWithoutExpression a (factorsOfProductAndQuotient F)).map (putVars ts)) &&
    checkNonzeroConstantWithPower cs c m

/-- The same for `u ^ (-m)` and `v ^ (-m)`. -/
def splitCheckInv (cs : List Condition) (F H u v c m : Expr) (ts : List (String × Expr)) : Bool :=
  let a : Expr := .pow (.pow u m) (.int (-1))
  allSubstitutionsAreConditions cs ts && expressionIsMember a (factorsOfProductAndQuotient F) && !m.closed && containsNoIntegral ["x"] m && containsNoIntegral ["x"] c &&
    samePerm (factorsOfProductAndQuotient H) (.pow (.pow v m) (.int (-1)) :: (factorsWithoutExpression a (factorsOfProductAndQuotient F)).map (putVars ts)) &&
    checkNonzeroConstantWithPower cs c m

theorem termIsDefined_pow_iff_and_exprValue_pow_of_not_closed {ρ : String → 𝕜} {a e : Expr} (h : e.closed = false) :
    (TermIsDefined I P ρ (.pow a e) ↔
      TermIsDefined I P ρ a ∧ TermIsDefined I P ρ e ∧ P.powDefined (exprValue I P ρ a) (exprValue I P ρ e)) ∧
      exprValue I P ρ (.pow a e) = P.pow (exprValue I P ρ a) (exprValue I P ρ e) := by
  cases e <;> simp_all [TermIsDefined, exprValue]

theorem InterpretationLaws.exprValue_update_of_not_occurs (L : InterpretationLaws I P) {env : String → 𝕜} (y : 𝕜) {e : Expr}
    (h : containsNoIntegral ["x"] e = true) :
    exprValue I P (Function.update env "x" y) e = exprValue I P env e ∧
      (TermIsDefined I P (Function.update env "x" y) e ↔ TermIsDefined I P env e) :=
  L.exprValue_congr_assignment (ρ := Function.update env "x" y) (ρ' := env) e fun m hm =>
    Function.update_of_ne (by simpa using List.all_eq_true.1 h m hm) _ _

variable (I P) in
/-- The bases: `u = c v`, and `u'`, `v'` are other forms of `u` and `v`. -/
def PowerOfProductSplits (cs : List Condition) (u u' v v' c : Expr) : Prop :=
  ∀ env : String → 𝕜, AllConditionsHold I P env cs → TermIsDefined I P env c → exprValue I P env c ≠ 0 → ∀ y : 𝕜,
    TermIsDefined I P (Function.update env "x" y) u →
      (TermIsDefined I P (Function.update env "x" y) u' ∧ TermIsDefined I P (Function.update env "x" y) v ∧
        TermIsDefined I P (Function.update env "x" y) v') ∧
      exprValue I P (Function.update env "x" y) u' = exprValue I P (Function.update env "x" y) u ∧
      exprValue I P (Function.update env "x" y) v' = exprValue I P (Function.update env "x" y) v ∧
      exprValue I P (Function.update env "x" y) u = exprValue I P env c * exprValue I P (Function.update env "x" y) v

/-- **`u ^ m = c ^ k u ^ q / v ^ q v ^ m`** for a base `u = c v` and `q = m - k`: the factor `C` is
given by its values. -/
theorem PowerOfProductSplitLaws.reductionHolds_of_factor_values (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {cs : List Condition} {F G C H : Expr}
    {n : String} (u u' v v' c m : Expr) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true) (hn : n ≠ "x" ∧ containsNoIntegral [n] C = true)
    (hG : ∀ ρ : String → 𝕜, TermIsDefined I P ρ G →
      TermIsDefined I P ρ F ∧ exprValue I P ρ G = exprValue I P ρ F ∧ S.Off (exprValue I P ρ v))
    (hv : S.Cont → ∀ env : String → 𝕜, ∀ x : 𝕜, (∀ᶠ y in 𝓝 x, TermIsDefined I P (Function.update env "x" y) v) →
      ContinuousAt (fun y => exprValue I P (Function.update env "x" y) v) x)
    (hr : PowerOfProductSplits I P cs u u' v v' c)
    (hC : ∀ env : String → 𝕜, AllConditionsHold I P env cs → TermIsDefined I P env m → TermIsDefined I P env c →
      exprValue I P env c ≠ 0 → ∃ j : ℤ, ∀ y : 𝕜, TermIsDefined I P (Function.update env "x" y) u' →
        TermIsDefined I P (Function.update env "x" y) v →
        P.powDefined (exprValue I P (Function.update env "x" y) u') (exprValue I P env m + j) →
        P.powDefined (exprValue I P (Function.update env "x" y) v) (exprValue I P env m + j) →
        P.pow (exprValue I P (Function.update env "x" y) v) (exprValue I P env m + j) ≠ 0 →
          TermIsDefined I P (Function.update env "x" y) C ∧
          exprValue I P (Function.update env "x" y) C = exprValue I P env c ^ (-j) *
            (P.pow (exprValue I P (Function.update env "x" y) u') (exprValue I P env m + j) *
              (P.pow (exprValue I P (Function.update env "x" y) v) (exprValue I P env m + j))⁻¹)) :
    ReductionHoldsForAllExponents I P "x" cs G (.app2 .mul C (.var n)) [(n, H)] := by
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨⟨⟨⟨⟨⟨hs, hF⟩, hm⟩, mx⟩, cx⟩, hH⟩, hc⟩ := hs
  refine L.reductionHolds_of_locally_constant_factor_and_quotients [.pow u m] [.pow v' m] _ _ (perm_cons_factorsWithoutExpression (mem_of_expressionIsMember hF)) (perm_of_samePerm hH) hn
    (fun ρ h => ⟨(hG ρ h).1, (hG ρ h).2.1⟩) (fun _ hc x => L.have_same_values_map_substitute_variables hc x hs _)
    fun env hcs x hG' => ?_
  obtain ⟨c1, c0, c2⟩ := checkNonzeroConstantWithPower.ne_zero_and_int_or_lnDefined hc L hcs
  have m1 := (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).1.1 ((factorsOfProductAndQuotient_prod_and_defined _ _).2.1 (hG _ hG'.self_of_nhds).1 _ (mem_of_expressionIsMember hF))
  rw [(L.exprValue_update_of_not_occurs x mx).2] at m1
  replace m1 := m1.2.1
  have key : ∀ y, TermIsDefined I P (Function.update env "x" y) G →
      TermIsDefined I P (Function.update env "x" y) u ∧
      P.powDefined (exprValue I P (Function.update env "x" y) u) (exprValue I P env m) ∧
      S.Off (exprValue I P (Function.update env "x" y) v) := fun y hy => by
    obtain ⟨h1, -, h2⟩ := hG _ hy
    have h3 := (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).1.1 ((factorsOfProductAndQuotient_prod_and_defined _ _).2.1 h1 _ (mem_of_expressionIsMember hF))
    rw [(L.exprValue_update_of_not_occurs y mx).1] at h3
    exact ⟨h3.1, h3.2.2, h2⟩
  obtain ⟨j, hj⟩ := hC env hcs m1 c1 c0
  have hR := fun y hy => hr env hcs c1 c0 y (key y hy).1
  obtain ⟨d1, d2, d3, d4, K, hK, e⟩ := S.eventually_const_shifted_pow_quotient L
    (fun h => hv h env x (hG'.mono fun y hy => (hR y hy).1.2.1)) c0 c2
    (hG'.mono fun y hy => ⟨(hR y hy).2.2.2, (key y hy).2⟩) j
  have hx := hG'.self_of_nhds
  obtain ⟨⟨r1, r2, r3⟩, r4, r5, r6⟩ := hR x hx
  have hCx := hj x r1 r2 (r4 ▸ d1) d3 d4
  have hCe : ∀ᶠ y in 𝓝 x, exprValue I P (Function.update env "x" y) C = exprValue I P env c ^ (-j) * K := by
    filter_upwards [hG', hK] with y hy h1
    obtain ⟨⟨s1, s2, s3⟩, s4, s5, s6⟩ := hR y hy
    have t2 := L.pow.shift_defined _ _ j h1.1
    rw [(hj y s1 s2 (s4 ▸ L.pow.shift_defined _ _ j (key y hy).2.1) t2
      (L.alg.ne_zero _ _ t2)).2, s4, h1.2]
  refine ⟨?_, hCx.1, (hasDerivAt_const x _).congr_of_eventuallyEq hCe, ?_⟩
  · simp only [List.mem_singleton, forall_eq]
    refine (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).1.2 ⟨r3, (L.exprValue_update_of_not_occurs x mx).2.2 m1, ?_⟩
    rwa [r5, (L.exprValue_update_of_not_occurs x mx).1]
  · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [(termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).2, (termIsDefined_pow_iff_and_exprValue_pow_of_not_closed hm).2, r5, (L.exprValue_update_of_not_occurs x mx).1, ← e, hCe.self_of_nhds]

/-- The factors of `C` are `Cs`, and `n` does not occur. -/
def checkFactorsOfConstant (C : Expr) (n : String) (Cs : List Expr) : Bool :=
  decide (n ≠ "x") && containsNoIntegral [n] C && samePerm (factorsOfProductAndQuotient C) Cs

theorem checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff {C : Expr} {n : String} {Cs : List Expr}
    (h : checkFactorsOfConstant C n Cs = true) : (n ≠ "x" ∧ containsNoIntegral [n] C = true) ∧ ∀ ρ : String → 𝕜,
      exprValue I P ρ C = (Cs.map (exprValue I P ρ)).prod ∧ (TermIsDefined I P ρ C ↔ ∀ a ∈ Cs, TermIsDefined I P ρ a) := by
  simp only [checkFactorsOfConstant, Bool.and_eq_true, decide_eq_true_eq] at h
  have p := perm_of_samePerm h.2
  exact ⟨h.1, fun ρ => ⟨by rw [(factorsOfProductAndQuotient_prod_and_defined ρ C).1, (p.map _).prod_eq], by
    rw [(factorsOfProductAndQuotient_prod_and_defined ρ C).2]
    exact ⟨fun h a ha => h a (p.mem_iff.2 ha), fun h a ha => h a (p.mem_iff.1 ha)⟩⟩⟩

variable (P) in
/-- The integrand `G` is `F` where `v` is off its cut. -/
def EqualValuesAwayFromCut (S : PowerOfProductSplitLaws P) (F G v : Expr) : Prop := ∀ ρ : String → 𝕜, TermIsDefined I P ρ G →
  TermIsDefined I P ρ F ∧ exprValue I P ρ G = exprValue I P ρ F ∧ S.Off (exprValue I P ρ v)

/-- `v` is continuous where it is defined, if the domain needs it. -/
def ContinuousIn (S : PowerOfProductSplitLaws P) (v : Expr) : Prop := S.Cont → ∀ env : String → 𝕜, ∀ x : 𝕜,
  (∀ᶠ y in 𝓝 x, TermIsDefined I P (Function.update env "x" y) v) →
    ContinuousAt (fun y => exprValue I P (Function.update env "x" y) v) x

/-- The exponent `m - k(m)`. -/
def fracPart (k : String) (m : Expr) : Expr :=
  .app2 .add m (.app2 .mul (.int (-1)) (.fn k (.cons m .nil)))

theorem InterpretationLaws.fracPart_spec (L : InterpretationLaws I P) {k : String} {m : Expr} {env : String → 𝕜}
    (h : ConditionHolds I P env (.int (.fn k (.cons m .nil)))) (mx : containsNoIntegral ["x"] m = true) :
    ∃ j : ℤ, ∀ y : 𝕜, TermIsDefined I P (Function.update env "x" y) (.fn k (.cons m .nil)) ∧
      exprValue I P (Function.update env "x" y) (.fn k (.cons m .nil)) = (-j : ℤ) ∧
      (∀ a : Expr, TermIsDefined I P (Function.update env "x" y) (.pow a (fracPart k m)) ↔
        TermIsDefined I P (Function.update env "x" y) a ∧ P.powDefined
          (exprValue I P (Function.update env "x" y) a) (exprValue I P env m + j)) ∧
      ∀ a : Expr, exprValue I P (Function.update env "x" y) (.pow a (fracPart k m)) =
        P.pow (exprValue I P (Function.update env "x" y) a) (exprValue I P env m + j) := by
  obtain ⟨hd, z, hz⟩ := h
  refine ⟨-z, fun y => ?_⟩
  have h1 := L.exprValue_update_of_not_occurs (env := env) y (e := .fn k (.cons m .nil))
    (by simpa [containsNoIntegral, Expr.varList] using mx)
  have h2 := L.exprValue_update_of_not_occurs (env := env) y mx
  have d2 : TermIsDefined I P env m := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 (by
    have := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hd
    simp only [DefinedWithPowers, DefinedArgumentsWithPowers, and_true] at this
    exact this.1)
  have e : exprValue I P env m + -1 * exprValue I P env (.fn k (.cons m .nil)) = exprValue I P env m + (-z : ℤ) := by
    rw [hz]; push_cast; ring
  have hq : ∀ a : Expr, _ := fun a => termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P)
    (ρ := Function.update env "x" y) (a := a) (e := fracPart k m) (by simp [fracPart, Expr.closed])
  have q1 : exprValue I P (Function.update env "x" y) (fracPart k m) = exprValue I P env m + (-z : ℤ) := by
    rw [← e, ← h1.1, ← h2.1]; simp [fracPart, exprValue]
  have q2 : TermIsDefined I P (Function.update env "x" y) (fracPart k m) := by
    simp only [fracPart, TermIsDefined, true_and]
    exact ⟨h2.2.2 d2, h1.2.2 hd⟩
  refine ⟨h1.2.2 hd, by rw [h1.1, hz, neg_neg], fun a => ?_, fun a => ?_⟩
  · rw [(hq a).1, q1]
    simp [q2]
  · rw [(hq a).2, q1]

theorem termIsDefined_inv {ρ : String → 𝕜} {a : Expr} :
    (TermIsDefined I P ρ (.pow a (.int (-1))) ↔ TermIsDefined I P ρ a ∧ exprValue I P ρ a ≠ 0) ∧
      exprValue I P ρ (.pow a (.int (-1))) = (exprValue I P ρ a)⁻¹ := by
  simp [TermIsDefined, exprValue]

theorem InterpretationLaws.exprValue_pow_integer_valued_function (L : InterpretationLaws I P) {ρ : String → 𝕜} {a : Expr} {k : String} {m : Expr} {z : ℤ}
    (h1 : TermIsDefined I P ρ (.fn k (.cons m .nil))) (h2 : exprValue I P ρ (.fn k (.cons m .nil)) = z)
    (h3 : TermIsDefined I P ρ a) (h4 : exprValue I P ρ a ≠ 0) :
    TermIsDefined I P ρ (.pow a (.fn k (.cons m .nil))) ∧
      exprValue I P ρ (.pow a (.fn k (.cons m .nil))) = exprValue I P ρ a ^ z := by
  have h := termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P) (ρ := ρ) (a := a) (e := .fn k (.cons m .nil))
    (by simp [Expr.closed])
  exact ⟨h.1.2 ⟨h3, h1, h2 ▸ L.pow.int_defined _ _ h4⟩, by rw [h.2, h2, L.pow.pow_int]⟩

/-- **The factor `c ^ k u ^ q / v ^ q`** with `q = m - k`, for a base `u = c v`. -/
theorem PowerOfProductSplitLaws.rewriting_holds_of_split_powers (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {cs : List Condition} {F G C H : Expr}
    {n : String} (u u' v v' c m : Expr) (k : String) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hk : hasCondition cs (.int (.fn k (.cons m .nil))) = true)
    (hC : checkFactorsOfConstant C n [.pow c (.fn k (.cons m .nil)), .pow u' (fracPart k m),
      .pow (.pow v (fracPart k m)) (.int (-1))] = true)
    (hG : EqualValuesAwayFromCut P S F G v) (hv : ContinuousIn S v) (hr : PowerOfProductSplits I P cs u u' v v' c) :
    ReductionHoldsForAllExponents I P "x" cs G (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hC⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine S.reductionHolds_of_factor_values L u u' v v' c m ts hs hn hG hv hr fun env hcs m1 c1 c0 => ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨j, hj⟩ := L.fracPart_spec (hcs.conditionHolds_of_contains_condition hk) hs.1.1.1.2
  refine ⟨j, fun y y1 y2 y3 y4 y5 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hj y
  have cc := L.exprValue_update_of_not_occurs (env := env) y hs.1.1.2
  obtain ⟨f1, f2⟩ := L.exprValue_pow_integer_valued_function g1 g2 (cc.2.2 c1) (by rwa [cc.1])
  refine ⟨(hC _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨f1, (g3 _).2 ⟨y1, y3⟩, termIsDefined_inv.1.2 ⟨(g3 _).2 ⟨y2, y4⟩, by rwa [g4]⟩⟩
  · simp only [(hC _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, f2,
      cc.1, g4, termIsDefined_inv.2]

/-- **The factor `u ^ q / (s ^ k v ^ q)`** with `s = c⁻¹` and `q = m - k`, for a base `u = c v`. -/
theorem PowerOfProductSplitLaws.reductionHolds_integer_part_with_inverse_constant (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {cs : List Condition}
    {F G C H : Expr} {n : String} (u u' v v' c s m : Expr) (k : String) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hk : hasCondition cs (.int (.fn k (.cons m .nil))) = true)
    (hC : checkFactorsOfConstant C n [.pow u' (fracPart k m), .pow (.pow s (.fn k (.cons m .nil))) (.int (-1)),
      .pow (.pow v (fracPart k m)) (.int (-1))] = true)
    (hG : EqualValuesAwayFromCut P S F G v) (hv : ContinuousIn S v) (hr : PowerOfProductSplits I P cs u u' v v' c)
    (sx : containsNoIntegral ["x"] s = true)
    (hsc : ∀ env : String → 𝕜, AllConditionsHold I P env cs → TermIsDefined I P env c → exprValue I P env c ≠ 0 →
      TermIsDefined I P env s ∧ exprValue I P env s = (exprValue I P env c)⁻¹) :
    ReductionHoldsForAllExponents I P "x" cs G (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hC⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine S.reductionHolds_of_factor_values L u u' v v' c m ts hs hn hG hv hr fun env hcs m1 c1 c0 => ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  obtain ⟨j, hj⟩ := L.fracPart_spec (hcs.conditionHolds_of_contains_condition hk) hs.1.1.1.2
  refine ⟨j, fun y y1 y2 y3 y4 y5 => ?_⟩
  obtain ⟨g1, g2, g3, g4⟩ := hj y
  obtain ⟨s1, s2⟩ := hsc env hcs c1 c0
  have cc := L.exprValue_update_of_not_occurs (env := env) y sx
  have s0 : exprValue I P (Function.update env "x" y) s ≠ 0 := by rw [cc.1, s2]; exact inv_ne_zero c0
  obtain ⟨f1, f2⟩ := L.exprValue_pow_integer_valued_function g1 g2 (cc.2.2 s1) s0
  refine ⟨(hC _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(g3 _).2 ⟨y1, y3⟩, termIsDefined_inv.1.2 ⟨f1, by rw [f2]; exact zpow_ne_zero _ s0⟩,
      termIsDefined_inv.1.2 ⟨(g3 _).2 ⟨y2, y4⟩, by rwa [g4]⟩⟩
  · simp only [(hC _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, f2,
      cc.1, g4, termIsDefined_inv.2, s2, inv_zpow, inv_inv]
    ring

/-- **The factor `u ^ m / v ^ m`** for a base `u = c v`. -/
theorem PowerOfProductSplitLaws.reductionHolds_power_quotient (S : PowerOfProductSplitLaws P) (L : InterpretationLaws I P) {cs : List Condition} {F G C H : Expr}
    {n : String} (u u' v v' c m : Expr) (ts : List (String × Expr))
    (hs : splitCheck cs F H u v' c m ts = true)
    (hC : checkFactorsOfConstant C n [.pow u' m, .pow (.pow v m) (.int (-1))] = true)
    (hG : EqualValuesAwayFromCut P S F G v) (hv : ContinuousIn S v) (hr : PowerOfProductSplits I P cs u u' v v' c) :
    ReductionHoldsForAllExponents I P "x" cs G (.app2 .mul C (.var n)) [(n, H)] := by
  obtain ⟨hn, hC⟩ := checkFactorsOfConstant.exprValue_eq_prod_and_defined_iff (I := I) (P := P) hC
  refine S.reductionHolds_of_factor_values L u u' v v' c m ts hs hn hG hv hr fun env hcs m1 c1 c0 => ?_
  simp only [splitCheck, Bool.and_eq_true, Bool.not_eq_true'] at hs
  refine ⟨0, fun y y1 y2 y3 y4 y5 => ?_⟩
  simp only [Int.cast_zero, add_zero] at y3 y4 y5 ⊢
  have mm := L.exprValue_update_of_not_occurs (env := env) y hs.1.1.1.2
  have o := hs.1.1.1.1.2
  have g : ∀ a : Expr, _ := fun a => termIsDefined_pow_iff_and_exprValue_pow_of_not_closed (I := I) (P := P)
    (ρ := Function.update env "x" y) (a := a) o
  refine ⟨(hC _).2.2 ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨(g _).1.2 ⟨y1, mm.2.2 m1, by rwa [mm.1]⟩, termIsDefined_inv.1.2
      ⟨(g _).1.2 ⟨y2, mm.2.2 m1, by rwa [mm.1]⟩, by rwa [(g _).2, mm.1]⟩⟩
  · simp only [(hC _).1, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      (g _).2, mm.1, termIsDefined_inv.2, neg_zero, zpow_zero, one_mul]

end

end OSR.Toolkit

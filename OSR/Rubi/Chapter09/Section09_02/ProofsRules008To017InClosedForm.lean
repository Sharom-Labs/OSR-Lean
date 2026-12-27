module

public import OSR.FractionalPower.LiteralPowers
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter09.Section09_02.StatedRules001To020
public import OSR.Toolkit.Hypergeometric2F1Calc
public import OSR.Toolkit.SubstitutionDomain
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EllipticPiComplex
import OSR.Toolkit.Hypergeometric2F1Range
import OSR.Toolkit.InverseTangentSubstitution
import OSR.Toolkit.PiecewiseLinear
import OSR.Toolkit.PiecewiseLinearIntegrals
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Rubi section 9.2: powers of two piecewise linear functions and `Hypergeometric2F1`

With `a = u'`, `b = v'`, and the locally constant `K = b u - a v`, the argument of `Hypergeometric2F1` in RUBI's
results is `z = -a v / K`, and `1 - z = b u / K`. Over ℝ the results have a value where `b u / K > 0`. On every
interval on which the integrand has a value, `b u / K` has one sign. Each rule has two real variants: one for
`b u / K > 0`, with RUBI's result, and one for the other sign, so together they cover all of ℝ. -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Toolkit.Hypergeometric2F1DerivativeLaws Filter Topology

/-- `b u / (b u - a v)`, for `a = u'` and `b = v'`. -/
def Section09_02.derivativeOfVTimesUOverWronskian : Expr := (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "v" (.args [.var "x"])))) (.int (-1))))

/-- `a v / (a v - b u)`, for `a = u'` and `b = v'`. -/
def Section09_02.derivativeUTimesVOverDifference : Expr := (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "u" (.args [.var "x"])))) (.int (-1))))

/-- `rubi09_02Rule008FunctionPowerOverFunctionClosedForm` where `b u / (b u - a v)` is positive. -/
def rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument : CalculusRule := {rubi09_02Rule008FunctionPowerOverFunctionClosedForm with
  id := rubi09_02Rule008FunctionPowerOverFunctionClosedForm.id ++ "PositiveArgument"
  conditions := rubi09_02Rule008FunctionPowerOverFunctionClosedForm.conditions ++ [.pred ⟨"osr1", "above"⟩ "x" (.args [Section09_02.derivativeOfVTimesUOverWronskian, .int 0]) (.args [])]
  offCutComplex := []}

/-- `rubi09_02Rule008FunctionPowerOverFunctionClosedForm` where `b u / (b u - a v)` is negative: there `b u / (a v)` is positive. -/
def rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument : CalculusRule := {rubi09_02Rule008FunctionPowerOverFunctionClosedForm with
  id := rubi09_02Rule008FunctionPowerOverFunctionClosedForm.id ++ "NegativeArgument"
  result := .app2 .mul (.app2 .mul (.pow (.fn "v" (.args [.var "x"])) (.var "n")) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.var "n")) (.int (-1))))
    (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [.int 1, .app2 .mul (.int (-1)) (.var "n"),
      .app2 .add (.app2 .mul (.int (-1)) (.var "n")) (.int 1),
      .app2 .mul (.app2 .mul (.int (-1)) (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"]))) (.fn "v" (.args [.var "x"]))))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.int (-1)))]))
  conditions := rubi09_02Rule008FunctionPowerOverFunctionClosedForm.conditions.take 2 ++ [.or (.nint (.var "n")) (.gt (.app2 .mul (.int (-1)) (.var "n")) (.int 0)),
    .pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"]))) (.pow (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))) (.int (-1)))), .int 0]) (.args [])]
  offCutComplex := []}

/-- `rubi09_02Rule017TwoFunctionPowersClosedForm` where `b u / (b u - a v)` is positive. -/
def rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument : CalculusRule := {rubi09_02Rule017TwoFunctionPowersClosedForm with
  id := rubi09_02Rule017TwoFunctionPowersClosedForm.id ++ "PositiveArgument"
  conditions := rubi09_02Rule017TwoFunctionPowersClosedForm.conditions ++ [.pred ⟨"osr1", "above"⟩ "x" (.args [Section09_02.derivativeOfVTimesUOverWronskian, .int 0]) (.args [])]
  offCutComplex := []}

/-- `rubi09_02Rule017TwoFunctionPowersClosedForm` with `u` and `v` exchanged, where `b u / (b u - a v)` is negative: there `a v / (a v - b u)` is
positive. -/
def rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument : CalculusRule := {rubi09_02Rule017TwoFunctionPowersClosedForm with
  id := rubi09_02Rule017TwoFunctionPowersClosedForm.id ++ "NegativeArgument"
  result := (.app2 .mul (.app2 .mul (.app2 .mul (.pow (.fn "v" (.args [(.var "x")])) (.var "n")) (.pow (.fn "u" (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1)))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.app2 .add (.var "m") (.int 1))) (.pow (.app2 .mul (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")])))) (.int (-1)))) (.var "n"))) (.int (-1)))) (.head ⟨"rubi1", "Hypergeometric2F1"⟩ (.args [(.app2 .mul (.int (-1)) (.var "n")), (.app2 .add (.var "m") (.int 1)), (.app2 .add (.var "m") (.int 2)), (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")]))) (.pow (.app2 .add (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [(.var "x")]))]) (.args [(.var "x")])) (.fn "v" (.args [(.var "x")]))) (.app2 .mul (.app2 .mul (.int (-1)) (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [(.var "x")]))]) (.args [(.var "x")]))) (.fn "u" (.args [(.var "x")])))) (.int (-1))))])))
  conditions := rubi09_02Rule017TwoFunctionPowersClosedForm.conditions.take 2 ++ [.or (.nint (.var "m")) (.gt (.app2 .add (.var "m") (.int 1)) (.int 0)),
    .pred ⟨"osr1", "apart"⟩ "x" (.args [(.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "u" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "v" (.args [.var "x"]))), (.app2 .mul (.bind ⟨"calculus1", "diff"⟩ "x" (.args [(.fn "v" (.args [.var "x"]))]) (.args [.var "x"])) (.fn "u" (.args [.var "x"])))]) (.args []),
    .pred ⟨"osr1", "above"⟩ "x" (.args [Section09_02.derivativeUTimesVOverDifference, .int 0]) (.args [])]
  offCutComplex := []}

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

/-- `v^(n + 1)` times the function. -/
theorem Section09_02.hasDerivAt_pow_mul_hypergeometric2F1 (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) {v : 𝕜 → 𝕜} {b c e n p q t : 𝕜}
    (hn : ¬IsNonpositiveInteger (n + 1)) (hc : c = n + 2) (hp : p = -q) (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n)
    (ho : Off (e * v t)) :
    HasDerivAt (fun y => P.pow (v y) (n + 1) * F q (n + 1) c (e * v y))
      ((n + 1) * b * P.pow (v t) n * P.pow (1 - e * v t) p) t := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv
  have h := H.hasDerivAt_factor_mul (y := fun y => P.pow (v y) (n + 1)) (z := fun y => e * v y) (ρ := b * (v t)⁻¹) hn
    (by rw [hc]; ring : c = n + 1 + 1) hp ho
    ((L.hasDerivAt_pow_comp hv (.inr v1)).congr_deriv (by
      rw [show n + 1 + -1 = n by ring, v3]
      field_simp))
    ((hv.const_mul e).congr_deriv (by field_simp))
  refine h.congr_deriv ?_
  simp only [v3]
  field_simp

/-- `u^m / (k u)^m` is locally constant. -/
theorem Section09_02.hasDerivAt_pow_div_scaled_pow_zero (L : InterpretationLaws I P) {u : 𝕜 → 𝕜} {a k m t : 𝕜} (hu : HasDerivAt u a t)
    (pu : P.powDefined (u t) m) (pq : P.powDefined (k * u t) m) :
    HasDerivAt (fun y => P.pow (u y) m * (P.pow (k * u y) m)⁻¹) 0 t := by
  obtain ⟨u0, -, -, -, u4⟩ := L.pow_shift pu
  obtain ⟨k0, -, -, -, k4⟩ := L.pow_shift pq
  have hk : k ≠ 0 := left_ne_zero_of_mul k0
  have z := L.alg.ne_zero _ _ pq
  refine ((L.hasDerivAt_pow_comp hu (.inr pu)).fun_mul ((L.hasDerivAt_pow_comp (hu.const_mul k) (.inr pq)).fun_inv z)).congr_deriv ?_
  rw [u4, k4]
  field_simp
  ring

/-- The derivative of the result of `rubi09_02Rule017TwoFunctionPowersClosedForm`. -/
theorem Section09_02.hasDerivAt_two_function_powers_result (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) {u v : 𝕜 → 𝕜} {a b K m n t : 𝕜} (hb : b ≠ 0)
    (hk : K ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬IsNonpositiveInteger (n + 1)) (hu : HasDerivAt u a t)
    (hv : HasDerivAt v b t) (pu : P.powDefined (u t) m) (pv : P.powDefined (v t) n)
    (pq : P.powDefined (b * u t * K⁻¹) m) (ho : Off (-1 * a * v t * K⁻¹)) :
    HasDerivAt (fun y => P.pow (u y) m * P.pow (v y) (n + 1) * (b * (n + 1) * P.pow (b * u y * K⁻¹) m)⁻¹ *
      F (-1 * m) (n + 1) (n + 2) (-1 * a * v y * K⁻¹)) (P.pow (u t) m * P.pow (v t) n) t := by
  have e1 : ∀ y, b * u y * K⁻¹ = b * K⁻¹ * u y := fun y => by ring
  have e2 : ∀ y, -1 * a * v y * K⁻¹ = -1 * a * K⁻¹ * v y := fun y => by ring
  simp only [e1, e2] at pq ho ⊢
  have h1 := hasDerivAt_pow_mul_hypergeometric2F1 L H (q := -1 * m) (p := m) hn rfl (by ring) hv pv ho
  have h2 := hasDerivAt_pow_div_scaled_pow_zero L hu pu pq
  have n0 : n + 1 ≠ 0 := ne_zero_of_not_isNonpositiveInteger hn
  have z := L.alg.ne_zero _ _ pq
  have e3 : 1 - -1 * a * K⁻¹ * v t = b * K⁻¹ * u t := by
    field_simp
    linear_combination eK
  rw [e3] at h1
  refine (((h2.fun_mul h1).const_mul (b * (n + 1))⁻¹).congr_deriv ?_).congr_of_eventuallyEq
    (.of_forall fun y => ?_)
  · generalize P.pow (b * K⁻¹ * u t) m = Z at *
    field_simp
    ring
  · simp only [mul_inv]
    ring

/-- The derivative of the result of `rubi09_02Rule008FunctionPowerOverFunctionClosedForm`. -/
theorem Section09_02.hasDerivAt_power_over_function_result (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) {u v : 𝕜 → 𝕜} {a b K n t : 𝕜} (hb : b ≠ 0)
    (hk : K ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬IsNonpositiveInteger (n + 1)) (h0 : u t ≠ 0)
    (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n) (ho : Off (-1 * a * v t * K⁻¹)) :
    HasDerivAt (fun y => P.pow (v y) (n + 1) * ((n + 1) * K)⁻¹ *
      F 1 (n + 1) (n + 2) (-1 * a * v y * K⁻¹)) (P.pow (v t) n * (u t)⁻¹) t := by
  have e2 : ∀ y, -1 * a * v y * K⁻¹ = -1 * a * K⁻¹ * v y := fun y => by ring
  simp only [e2] at ho ⊢
  have h1 := hasDerivAt_pow_mul_hypergeometric2F1 L H (q := 1) (p := -1) hn rfl rfl hv pv ho
  have n0 : n + 1 ≠ 0 := ne_zero_of_not_isNonpositiveInteger hn
  have e3 : 1 - -1 * a * K⁻¹ * v t = b * K⁻¹ * u t := by
    field_simp
    linear_combination eK
  rw [e3, L.pow.pow_neg_one] at h1
  refine ((h1.const_mul ((n + 1) * K)⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · field_simp
  · ring

/-- The derivative of the result of `rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument`. -/
theorem Section09_02.hasDerivAt_power_over_function_result_inverse_argument (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) {u v : 𝕜 → 𝕜} {a b K n t : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) (eK : K = b * u t + -1 * a * v t) (hn : ¬IsNonpositiveInteger (-1 * n)) (h0 : u t ≠ 0)
    (hv : HasDerivAt v b t) (pv : P.powDefined (v t) n) (ho : Off (-1 * K * (a * v t)⁻¹)) :
    HasDerivAt (fun y => P.pow (v y) n * (a * n)⁻¹ *
      F 1 (-1 * n) (-1 * n + 1) (-1 * K * (a * v y)⁻¹)) (P.pow (v t) n * (u t)⁻¹) t := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := L.pow_shift pv
  have n0 : n ≠ 0 := fun h => ne_zero_of_not_isNonpositiveInteger hn (by rw [h]; ring)
  have h := H.hasDerivAt_factor_mul (a := 1) (y := fun y => P.pow (v y) n) (z := fun y => -1 * K * (a * v y)⁻¹)
    (ρ := -1 * b * (v t)⁻¹) (p := -1) hn rfl rfl ho
    ((L.hasDerivAt_pow_comp hv (.inr pv)).congr_deriv (by rw [v4]; ring))
    ((((hv.const_mul a).fun_inv (mul_ne_zero ha v0)).const_mul (-1 * K)).congr_deriv (by field_simp))
  have e3 : 1 - -1 * K * (a * v t)⁻¹ = b * u t * (a * v t)⁻¹ := by
    field_simp
    linear_combination eK
  rw [e3, L.pow.pow_neg_one] at h
  refine ((h.const_mul (a * n)⁻¹).congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun y => ?_)
  · field_simp
  · ring

theorem Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos (H : Hypergeometric2F1DerivativeLaws I P F Off) {n : 𝕜}
    (h : (¬∃ k : ℤ, n = k) ∨ I.lt 0 (n + 1)) : ¬IsNonpositiveInteger (n + 1) :=
  h.elim (fun h => not_isNonpositiveInteger_iff.2 fun m hm => h ⟨-m - 1, by push_cast; linear_combination hm⟩) (H.pos _)

theorem Section09_02.not_isNonpositiveInteger_neg_of_ne_intCast_or_pos (H : Hypergeometric2F1DerivativeLaws I P F Off) {n : 𝕜}
    (h : (¬∃ k : ℤ, n = k) ∨ I.lt 0 (-1 * n)) : ¬IsNonpositiveInteger (-1 * n) :=
  h.elim (fun h => not_isNonpositiveInteger_iff.2 fun m hm => h ⟨m, by push_cast; linear_combination -hm⟩) (H.pos _)

theorem rubi09_02Rule017TwoFunctionPowersClosedForm_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule017TwoFunctionPowersClosedForm.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedForm.body)
    (hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) (env "m") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule017TwoFunctionPowersClosedForm.body) t := by
  rw [rubi09_02Rule017TwoFunctionPowersClosedForm] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_isNonpositiveInteger hn
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") ∧ Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_two_function_powers_result L H hb hk rfl hn d1 d2 h0.1.2 h0.2.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.2.2).2.1
  have p2 : ¬b * (env "n" + 1) * P.pow (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") = 0 :=
    mul_ne_zero (mul_ne_zero hb n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "m") (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.1.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.body)
    (hB : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning) (hr : ∀ r : ℝ, 0 < r → P.powDefined (r : 𝕜) (env "m") ∧ Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.body) t := by
  simp only [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument, rubi09_02Rule017TwoFunctionPowersClosedForm, List.cons_append, List.nil_append, Section09_02.derivativeOfVTimesUOverWronskian] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_isNonpositiveInteger hn
  have hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) (env "m") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") ∧ Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_two_function_powers_result L H hb hk rfl hn d1 d2 h0.1.2 h0.2.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.2.2).2.1
  have p2 : ¬b * (env "n" + 1) * P.pow (b * I.ext.fn "u" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) (env "m") = 0 :=
    mul_ne_zero (mul_ne_zero hb n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "m") (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.1.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.body)
    (hB : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning) (hr : ∀ r : ℝ, 0 < r → P.powDefined (r : 𝕜) (env "n") ∧ Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.body) t := by
  simp only [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument, rubi09_02Rule017TwoFunctionPowersClosedForm, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero, Section09_02.derivativeUTimesVOverDifference] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.1.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.2.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t]) ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g1.2, g2.1⟩ ⟨g2.2, g1.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  replace hK := hK.mono fun y hy => (by linear_combination -hy :
    a * I.ext.fn "v" [y] + -1 * b * I.ext.fn "u" [y] = a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])
  have hn := Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos H (n := env "m") hc.2.2.1
  have n0 := ne_zero_of_not_isNonpositiveInteger hn
  have hq : ∀ᶠ y in 𝓝 t, P.powDefined (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y])⁻¹) (env "n") ∧
      Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, P.powDefined (a * I.ext.fn "v" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) (env "n") ∧ Off (-1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    refine ⟨hy.1, ?_⟩
    convert hy.2 using 1
    linear_combination (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_two_function_powers_result L H ha hk rfl hn d2 d1 h0.2.2 h0.1.2 hq.self_of_nhds.1 hq.self_of_nhds.2) (by read_rule; ring) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬a * (env "m" + 1) * P.pow (a * I.ext.fn "v" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹) (env "n") = 0 :=
    mul_ne_zero (mul_ne_zero ha n0) (L.alg.ne_zero _ _ hy0.1)
  have p3 := (H.dom (-1 * env "n") (env "m" + 1) (env "m" + 2) (-1 * b * I.ext.fn "u" [y] * (a * I.ext.fn "v" [t] + -1 * b * I.ext.fn "u" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0.2⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.2.2, hy0.1, hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedForm_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule008FunctionPowerOverFunctionClosedForm.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedForm.body)
    (hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹)) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedForm.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedForm.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule008FunctionPowerOverFunctionClosedForm.body) t := by
  rw [rubi09_02Rule008FunctionPowerOverFunctionClosedForm] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_isNonpositiveInteger hn
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    convert hy using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_power_over_function_result (u := fun y => I.ext.fn "u" [y]) L H hb hk rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬(env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) = 0 := mul_ne_zero n0 hk
  have p3 := (H.dom 1 (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning) (hA : ApartHeadHasItsMeaning I)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.body)
    (hB : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning) (hr : ∀ r : ℝ, 0 < r → Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.body) t := by
  simp only [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument, rubi09_02Rule008FunctionPowerOverFunctionClosedForm, List.cons_append, List.nil_append, Section09_02.derivativeOfVTimesUOverWronskian] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hk : b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t] ≠ 0 := by
    have hk := hA _ _ hc.2.2.2.1.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
    simp only [e1, e2] at hk
    exact fun h => hk (by linear_combination h)
  have hn := Section09_02.not_isNonpositiveInteger_add_one_of_ne_intCast_or_pos H (n := env "n") hc.2.2.1
  have n0 := ne_zero_of_not_isNonpositiveInteger hn
  have hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] + -1 * I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv, hK] with y hy h1 h2 h3
    have hB := (hB _ _).1 hc.2.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, h3, hk, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹) := by
    filter_upwards [hq, hu, hv, hK] with y hy hy1 hy2 hy3
    simp only [hy1.2.1, hy2.2.1, hy3] at hy
    convert hy using 1
    linear_combination (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹ * hy3 + mul_inv_cancel₀ hk
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_power_over_function_result (u := fun y => I.ext.fn "u" [y]) L H hb hk rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK] with y hy hy0 hy1 hy2 hy3
  have p1 := (L.pow_shift hy.1.2).2.1
  have p2 : ¬(env "n" + 1) * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) = 0 := mul_ne_zero n0 hk
  have p3 := (H.dom 1 (env "n" + 1) (env "n" + 2) (-1 * a * I.ext.fn "v" [y] * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hk, p1, p2, p3, not_false_eq_true, and_self]

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument_result_hasDerivAt_integrand (L : InterpretationLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off) (rd : DerivativeHeadHasItsMeaning I)
    (hP : I.ext.GivesMeaning Heads.piecewiseLinear.sym Heads.piecewiseLinearMeaning)
    {env : String → 𝕜} {t : 𝕜} (hc : AllConditionsHold I P env rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.conditions)
    (hF : ∀ᶠ v in 𝓝 t, TermIsDefined I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.body)
    (hB : I.ext.GivesMeaning Heads.differByPositiveReal.sym Heads.differByPositiveRealMeaning) (hr : ∀ r : ℝ, 0 < r → Off (1 - (r : 𝕜))) :
    (∀ᶠ v in 𝓝 t, DefinedWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.result) ∧
      HasDerivAt (fun v => evalWithPowers I P (Function.update env "x" v) rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.result)
        (evalWithPowers I P (Function.update env "x" t) rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.body) t := by
  simp only [rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument, rubi09_02Rule008FunctionPowerOverFunctionClosedForm, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero] at hc hF ⊢
  simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
  read_rule at hc hF
  obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
  replace hu := hu t (hF.mono fun y hy => hy.2.1)
  obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
  replace hv := hv t (hF.mono fun y hy => hy.1.1)
  have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
  have h0 := hF.self_of_nhds
  obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
  obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
  have hn := Section09_02.not_isNonpositiveInteger_neg_of_ne_intCast_or_pos H (n := env "n") hc.2.2.1
  have n0 : env "n" ≠ 0 := fun h => ne_zero_of_not_isNonpositiveInteger hn (by rw [h]; ring)
  have v0 : ∀ᶠ y in 𝓝 t, I.ext.fn "v" [y] ≠ 0 := hF.mono fun y hy => (L.pow_shift hy.1.2).1
  have hq : ∀ᶠ y in 𝓝 t, Off (1 - I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "v" [v]] [y] * I.ext.fn "u" [y] * (I.ext.bind ⟨"calculus1", "diff"⟩ [fun v => I.ext.fn "u" [v]] [y] * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hF, hu, hv] with y hy h1 h2 
    have hB := (hB _ _).1 hc.2.2.2.2 y ?_ trivial
    · simp only [toInt?_neg_one, zpow_neg_one, zero_add] at hB
      obtain ⟨r, r0, hB⟩ := hB
      rw [hB]
      exact hr r r0
    · simp only [toInt?_neg_one, Option.some.injEq, exists_eq_left', Int.reduceNeg, Int.reduceLT, forall_const, h1.2.1, h2.2.1,
        h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, mul_ne_zero ha (L.pow_shift hy.1.2).1, not_false_eq_true, and_self]
  replace hq : ∀ᶠ y in 𝓝 t, Off (-1 * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * I.ext.fn "v" [y])⁻¹) := by
    filter_upwards [hq, hu, hv, hK, v0] with y hy hy1 hy2 hy3 v0
    simp only [hy1.2.1, hy2.2.1] at hy
    convert hy using 1
    linear_combination (a * I.ext.fn "v" [y])⁻¹ * hy3 + mul_inv_cancel₀ (mul_ne_zero ha v0)
  refine L.hasDerivAt_evalWithPowers_of_hasDerivAt (Section09_02.hasDerivAt_power_over_function_result_inverse_argument (u := fun y => I.ext.fn "u" [y]) L H ha hb rfl hn h0.2.2 d2 h0.1.2 hq.self_of_nhds) (by read_rule) ?_
  filter_upwards [hF, hq, hu, hv, hK, v0] with y hy hy0 hy1 hy2 hy3 v0
  have p1 : ¬a * env "n" = 0 := mul_ne_zero ha n0
  have p2 : ¬a * I.ext.fn "v" [y] = 0 := mul_ne_zero ha v0
  have p3 := (H.dom 1 (-1 * env "n") (-1 * env "n" + 1) (-1 * (b * I.ext.fn "u" [t] + -1 * a * I.ext.fn "v" [t]) * (a * I.ext.fn "v" [y])⁻¹)).2
    (.inl ⟨by ring, hn, .inl hy0⟩)
  read_rule
  simp only [hy1.2.1, hy2.2.1, hy3, H.head, L.pow.pow_neg_one, toInt?_neg_one, Option.some.injEq, exists_eq_left',
    Int.reduceNeg, Int.reduceLT, forall_const, true_or, hy1.2.2.1, hy1.2.2.2.1, hy1.2.2.2.2, hy2.2.2.1, hy2.2.2.2.1, hy2.2.2.2.2,
    hy.2.2, hy.1.2, p1, p2, p3, not_false_eq_true, and_self]

end

noncomputable def rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    Heads.nowhereEqual, OSR.Heads.piecewiseLinear, Heads.differByPositiveReal]

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.nowhereEqual, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE env hcs t hF =>
    rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument_result_hasDerivAt_integrand (.realWithHeads E) (.real (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads]) hE) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads]) _ rfl) (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads]) hE)
      ((InterpretationLaws.realWithHeads E).allConditionsHold_of_conditions hcs) (hF.mono fun v hv => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
      (hE Heads.differByPositiveReal (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormPositiveArgument.heads]) _ rfl) fun r r0 => (by change 1 - r < 1; linarith)⟩

noncomputable def rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    OSR.Heads.piecewiseLinear, Heads.differByPositiveReal]

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE env hcs t hF =>
    rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument_result_hasDerivAt_integrand (.realWithHeads E) (.real (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads]) hE) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads]) _ rfl)
      ((InterpretationLaws.realWithHeads E).allConditionsHold_of_conditions hcs) (hF.mono fun v hv => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
      (hE Heads.differByPositiveReal (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedFormNegativeArgument.heads]) _ rfl) fun r r0 => (by change 1 - r < 1; linarith)⟩

noncomputable def rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    Heads.nowhereEqual, OSR.Heads.piecewiseLinear, Heads.differByPositiveReal]

theorem rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.nowhereEqual, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE env hcs t hF =>
    rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument_result_hasDerivAt_integrand (.realWithHeads E) (.real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads]) hE) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads]) _ rfl) (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads]) hE)
      ((InterpretationLaws.realWithHeads E).allConditionsHold_of_conditions hcs) (hF.mono fun v hv => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
      (hE Heads.differByPositiveReal (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormPositiveArgument.heads]) _ rfl) fun r r0 => ⟨.inl r0, by change 1 - r < 1; linarith⟩⟩

noncomputable def rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads : List HeadSemantics := [OSR.Heads.hypergeometric2F1, OSR.Heads.derivative,
    Heads.nowhereEqual, OSR.Heads.piecewiseLinear, Heads.differByPositiveReal]

theorem rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.nowhereEqual, Heads.piecewiseLinear, Heads.differByPositiveReal], fun E hE env hcs t hF =>
    rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument_result_hasDerivAt_integrand (.realWithHeads E) (.real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads]) hE) (derivativeHeadHasItsMeaning_real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads]) _ rfl) (apartHeadHasItsMeaning_real (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads]) hE)
      ((InterpretationLaws.realWithHeads E).allConditionsHold_of_conditions hcs) (hF.mono fun v hv => ((InterpretationLaws.realWithHeads E).evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv)
      (hE Heads.differByPositiveReal (by simp [rubi09_02Rule017TwoFunctionPowersClosedFormNegativeArgument.heads]) _ rfl) fun r r0 => ⟨.inl r0, by change 1 - r < 1; linarith⟩⟩

theorem rubi09_02Rule008FunctionPowerOverFunctionClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads rubi09_02Rule008FunctionPowerOverFunctionClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.nowhereEqual, Heads.piecewiseLinear])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_) fun E hE env hcs t hF hC => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have hc := L.allConditionsHold_of_conditions hcs
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) hE
    have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) _ rfl
    have hA := apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) hE
    simp only [rubi09_02Rule008FunctionPowerOverFunctionClosedForm] at hc hF
    simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
    read_rule at hc hF
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
    replace hu := hu t (hF.mono fun y hy => hy.2.1)
    obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
    replace hv := hv t (hF.mono fun y hy => hy.1.1)
    have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
    have hk : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := by
      obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
      obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
      have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
      simp only [e1, e2] at hk
      exact fun h => hk (by linear_combination h)
    refine ⟨?_, fun _ => b * a * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t])⁻¹, ?_⟩
    · filter_upwards [hu, hv, hK] with y h1 h2 h3
      refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      simp only [rubi09_02Rule008FunctionPowerOverFunctionClosedForm]
      read_rule
      simp only [h1.2.1, h2.2.1, h3, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, hk,
        not_false_eq_true, and_self]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hu, (hu.and (hv.and hK)).eventually_nhds] with y h1 h2
      refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
        mul_ne_zero (mul_ne_zero hb ha) (inv_ne_zero hk)⟩
      filter_upwards [h2] with w hw
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      simp only [rubi09_02Rule008FunctionPowerOverFunctionClosedForm]
      read_rule
      simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi09_02Rule008FunctionPowerOverFunctionClosedForm_result_hasDerivAt_integrand L (.complex (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) hE) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) _ rfl) (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule008FunctionPowerOverFunctionClosedForm.heads]) hE)
      (L.allConditionsHold_of_conditions hcs) (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) (hC.mono fun y hy => ?_)
    have h := hy _ (List.mem_singleton.2 rfl)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    exact (by change 1 - (1 - _) ∈ _; rw [sub_sub_cancel]; exact h)

theorem rubi09_02Rule017TwoFunctionPowersClosedForm_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi09_02Rule017TwoFunctionPowersClosedForm.heads rubi09_02Rule017TwoFunctionPowersClosedForm .complex := .of_off_all_cuts (by decide) <| by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_of_complex_antiderivative rfl rfl (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm])
    (by simp [AllHeadsHaveMeaning, rubi09_02Rule017TwoFunctionPowersClosedForm.heads, Heads.hypergeometric2F1, Heads.derivative, Heads.nowhereEqual, Heads.piecewiseLinear])
    (fun E hE => branchCutsAreThin_of_hasNonzeroDerivativeNear fun env hcs t hF e he => ?_) fun E hE env hcs t hF hC => ?_
  · have L := InterpretationLaws.complexWithHeads E
    have hc := L.allConditionsHold_of_conditions hcs
    replace hF := hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv
    have rd := derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) hE
    have hP := hE Heads.piecewiseLinear (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) _ rfl
    have hA := apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) hE
    simp only [rubi09_02Rule017TwoFunctionPowersClosedForm] at hc hF
    simp only [AllConditionsHold, ConditionHolds, conditionHoldsWithPowers_pred_iff_of_hasOnlyIntegerLiteralExponents L.pow, hasOnlyIntegerLiteralExponents, Bool.and_self] at hc
    read_rule at hc hF
    obtain rfl := List.mem_singleton.1 he
    obtain ⟨a, ha, hu⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "u") hP rd hc.1.2
    replace hu := hu t (hF.mono fun y hy => hy.1.1)
    obtain ⟨b, hb, hv⟩ := PiecewiseLinear.exists_const_deriv_and_diff_head_eq (f := "v") hP rd hc.2.1.2
    replace hv := hv t (hF.mono fun y hy => hy.2.1)
    have hK := PiecewiseLinear.eventually_const_cross_combination (hu.mono fun _ h => h.1) (hv.mono fun _ h => h.1)
    have hk : b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t] ≠ 0 := by
      obtain ⟨d1, e1, g1⟩ := hu.self_of_nhds
      obtain ⟨d2, e2, g2⟩ := hv.self_of_nhds
      have hk := hA _ _ hc.2.2.2.2 t ⟨g2.2, g1.1⟩ ⟨g1.2, g2.1⟩
      simp only [e1, e2] at hk
      exact fun h => hk (by linear_combination h)
    refine ⟨?_, fun _ => b * a * (b * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "u" [t] + -1 * a * (FieldInterpretation.complex.withHeadInterpretation E).ext.fn "v" [t])⁻¹, ?_⟩
    · filter_upwards [hu, hv, hK] with y h1 h2 h3
      refine (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 ?_
      simp only [rubi09_02Rule017TwoFunctionPowersClosedForm]
      read_rule
      simp only [h1.2.1, h2.2.1, h3, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2, hk,
        not_false_eq_true, and_self]
    · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
      filter_upwards [hu, (hu.and (hv.and hK)).eventually_nhds] with y h1 h2
      refine ⟨((h1.1.const_mul b).mul_const _).congr_of_eventuallyEq ?_,
        mul_ne_zero (mul_ne_zero hb ha) (inv_ne_zero hk)⟩
      filter_upwards [h2] with w hw
      rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1]
      simp only [rubi09_02Rule017TwoFunctionPowersClosedForm]
      read_rule
      simp only [hw.1.2.1, hw.2.1.2.1, hw.2.2]
  · have L := InterpretationLaws.complexWithHeads E
    refine rubi09_02Rule017TwoFunctionPowersClosedForm_result_hasDerivAt_integrand L (.complex (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) hE) (derivativeHeadHasItsMeaning_complex (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) hE)
      (hE Heads.piecewiseLinear (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) _ rfl) (apartHeadHasItsMeaning_complex (by simp [rubi09_02Rule017TwoFunctionPowersClosedForm.heads]) hE)
      (L.allConditionsHold_of_conditions hcs) (hF.mono fun v hv => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hv) (hC.mono fun y hy => ?_)
    have h := hy _ (List.mem_singleton.2 rfl)
    rw [(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1] at h
    read_rule at h
    exact ⟨.inl h, by change 1 - (1 - _) ∈ _; rw [sub_sub_cancel]; exact h⟩

end

end OSR.Rubi

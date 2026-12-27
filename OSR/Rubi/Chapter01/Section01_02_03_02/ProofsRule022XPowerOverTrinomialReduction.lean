module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Toolkit
public import OSR.Rubi.Chapter01.Section01_02_03_02.Lemmas.Provenance
public import OSR.Rubi.Chapter01.Section01_02_03_02.StatedRules005To041AndVersion4_16Rule006
import OSR.Decide
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.IntegerPowers
import OSR.Toolkit.WeakerConditions

@[expose] public section
noncomputable section

/-! # Rubi section 1.2.3.2: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology

/-- rubi01_02_03_02Rule022XPowerOverTrinomialReduction with NeQ[Multiply[c, Add[m, Multiply[-1, 2, n], 1]], 0]; NeQ[c, 0] -/
def rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate : CalculusRule where
  id := "integration.rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate"; legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:18"
  shape := .antiderivRec; x := "x"
  body := (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.var "m")) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.var "n2")))) (.int (-1))))
  result := (.app2 .add (.app2 .mul (.app2 .mul (.pow (.var "d") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1)))) (.pow (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int (-1)))) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.pow (.var "d") (.app2 .mul (.int 2) (.var "n")))) (.pow (.var "c") (.int (-1)))) (.var "I1")))
  integrals := [("I1", .app2 .mul (.app2 .mul (.pow (.app2 .mul (.var "d") (.var "x")) (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n")))) (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n"))))) (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.var "n")))) (.app2 .mul (.var "c") (.pow (.var "x") (.app2 .mul (.int 2) (.var "n"))))) (.int (-1))))]
  independent := ["a", "b", "c", "d", "m", "n", "n2"]
  conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0), .int (.var "n"), .gt (.var "n") (.int 0), .gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1))),
    .ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0),
    .ne (.var "c") (.int 0)]
  priority := 9222
  description := "rubi01_02_03_02Rule022XPowerOverTrinomialReduction with NeQ[Multiply[c, Add[m, Multiply[-1, 2, n], 1]], 0]; NeQ[c, 0]"
  provenance := Section01_02_03_02.provenanceFromIntegrationRulesAndRubi "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p:18" "1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.2 (d x)^m (a+b x^n+c x^(2 n))^p.m#18"

end

section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open OSR OSR.Calculus Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws_integer_exponents [CharZero 𝕜] (I : FieldInterpretation 𝕜) (hlt : ∀ q r : ℚ, I.lt (q : 𝕜) (r : 𝕜) ↔ q < r) :
    ReductionHolds I "x" rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.conditions rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.body rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.result rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.integrals := by
  intro env hc t hF
  have ord : ∀ (x y : ℤ), I.lt (x : 𝕜) (y : 𝕜) → x < y := by
    intro x y h
    have h' : I.lt ((x : ℚ) : 𝕜) ((y : ℚ) : 𝕜) := by rw [Rat.cast_intCast, Rat.cast_intCast]; exact h
    exact_mod_cast (hlt _ _).1 h'
  have hn2 : env "n2" = 2 * env "n" := by
    have h := hc (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have gn := hc (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate])
  rcases hk_m : I.toInt? (env "m") with _ | k
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, Defined, eval, hk_m] at h
  rcases hk_n : I.toInt? (env "n") with _ | j
  · exfalso; have h := hF.self_of_nhds; simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, Defined, eval, hk_m, hk_n] at h
  have hk_p : I.toInt? (-1 : 𝕜) = some (-1) := Toolkit.toInt_neg_one I
  have h_p : True := trivial
  let q : ℤ := 0
  have h_m : env "m" = (k : 𝕜) := (I.toInt?_eq _ _).1 hk_m
  have h_n : env "n" = (j : 𝕜) := (I.toInt?_eq _ _).1 hk_n
  have hj : 0 < j := by
    simp only [Condition.Holds, Defined, eval, true_and] at gn; rw [h_n] at gn; exact ord _ _ (by simpa using gn)
  have e2 : I.toInt? (env "n2") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [hn2, h_n]; push_cast; ring)
  have e2' : I.toInt? (2 * env "n") = some (2 * j) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have em1 : I.toInt? (env "m" + 1) = some (k + 1) := (I.toInt?_eq _ _).2 (by rw [h_m]; push_cast; ring)
  have ej21 : I.toInt? (2 * env "n" + -1 * 1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ej21' : I.toInt? (2 * env "n" + -1) = some (2 * j - 1) := (I.toInt?_eq _ _).2 (by rw [h_n]; push_cast; ring)
  have ek2 : I.toInt? (env "m" + -1 * 2 * env "n") = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek2' : I.toInt? (env "m" + -(2 * env "n")) = some (k - 2 * j) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21 : I.toInt? (env "m" + -1 * 2 * env "n" + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have ek21' : I.toInt? (env "m" + -(2 * env "n") + 1) = some (k - 2 * j + 1) := (I.toInt?_eq _ _).2 (by rw [h_m, h_n]; push_cast; ring)
  have hsq : ∀ w : 𝕜, w ^ (2 * j) = (w ^ j) ^ 2 := by
    intro w; rw [mul_comm, zpow_mul]; norm_cast
  have hj0 : ¬ j < 0 := by omega
  have hj2 : ¬ 2 * j < 0 := by omega
  have hY := hasDerivAt_zpow j t (Or.inr (by omega))
  have hQd : HasDerivAt (fun w => (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2)) (env "b" * ((j : 𝕜) * t ^ (j - 1)) + env "c" * ((2 : ℕ) * (t ^ j) ^ (2 - 1) * ((j : 𝕜) * t ^ (j - 1)))) t :=
    ((hY.const_mul (env "b")).const_add (env "a")).add ((hY.pow 2).const_mul (env "c"))
  have rtj : t ^ j = t ^ (j - 1) * t := by
    rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]
  have gm := hc (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate])
  have hk : 2 * j - 1 < k := by
    simp only [Condition.Holds, Defined, eval, true_and] at gm; rw [h_m, h_n] at gm
    exact ord _ _ (by push_cast; simpa [sub_eq_add_neg] using gm)
  have hk0 : ¬ k < 0 := by omega
  have hkj : ¬ k - 2 * j < 0 := by omega
  have hkj1 : ¬ k - 2 * j + 1 < 0 := by omega
  have hj21 : ¬ 2 * j - 1 < 0 := by omega
  have hA0 := hc (.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate])
  simp [Condition.Holds, Defined, eval] at hA0
  have hc0 : env "c" ≠ 0 := by
    have h := hc (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]); simpa [Condition.Holds, Defined, eval] using h
  have hBody : ∀ w, Defined I (Function.update env "x" w) rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.body → (env "a" + env "b" * w ^ j + env "c" * (w ^ j) ^ 2) ≠ 0 := by
    intro w h
    simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hk0] at h
    first | exact h | exact h.2
  refine ⟨fun i hi => ?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · simp only [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false] at hi
    subst hi
    filter_upwards [hF] with w hw
    have h1 := hBody w hw
    simp [Defined, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hkj, h1]
  · filter_upwards [hF] with w hw
    simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, Defined, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, hj0, hj2, hj21, hkj1, hA0, hc0]
  · simp only [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, List.mem_cons, List.not_mem_nil, or_false, forall_eq] at hΦ
    have hQ0 := hBody t hF.self_of_nhds
    have hΦ' : HasDerivAt (Φ "I1") ((env "d" * t) ^ (k - 2 * j) * (env "a" + env "b" * t ^ j) * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2)⁻¹) t := by
      convert hΦ using 1
      simp [eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hEF : eval I (Function.update env "x" t) rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.body = (env "d" * t) ^ k * (env "a" + env "b" * t ^ j + env "c" * (t ^ j) ^ 2)⁻¹ := by
      simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, eval, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two]
    have hfun : (fun w => eval I (assignmentWithIntegralValues env (rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.integrals.map (·.1)) Φ "x" w) rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.result) =
        fun w => env "d" ^ (2 * j - 1) * (env "d" * w) ^ (k - 2 * j + 1) * (env "c" * (env "m" + -1 * 2 * env "n" + 1))⁻¹ +
          -1 * env "d" ^ (2 * j) * (env "c")⁻¹ * Φ "I1" w := by
      funext w
      simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, eval, assignmentWithIntegralValues, hk_m, hk_n, hk_p, e2, e2', hsq, em1, ej21, ej21', ek2, ek2', ek21, ek21', Toolkit.toInt_neg_one, Toolkit.toInt_two, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff]
      try first | ring1 | simp
    rw [hfun, hEF]
    have hEp := HasDerivAt.comp t (hasDerivAt_zpow (k - 2 * j + 1) _ (Or.inr (by omega))) ((hasDerivAt_id' t).const_mul (env "d"))
    refine (((hEp.const_mul (env "d" ^ (2 * j - 1))).mul_const _).add (hΦ'.const_mul _)).congr_deriv ?_
    simp only [Function.comp_def, add_sub_cancel_right]
    have za : ∀ (A : 𝕜) (x y : ℤ), 0 ≤ x → 0 ≤ y → A ^ (x + y) = A ^ x * A ^ y := by
      intro A x y hx hy
      lift x to ℕ using hx
      lift y to ℕ using hy
      rw [← Nat.cast_add, zpow_natCast, zpow_natCast, zpow_natCast, pow_add]
    rw [show (env "d" * t) ^ k = (env "d" * t) ^ (k - 2 * j) * (env "d" * t) ^ (2 * j) by rw [← za _ _ _ (by omega) (by omega)]; congr 1; ring,
      mul_zpow (env "d") t (2 * j), hsq t,
      show env "d" ^ (2 * j) = env "d" ^ (2 * j - 1) * env "d" by rw [← Toolkit.zpow_add_one_of _ _ (Or.inr (by omega)), sub_add_cancel]]
    generalize (env "d" * t) ^ (k - 2 * j) = Ek
    generalize env "d" ^ (2 * j - 1) = D1
    generalize t ^ j = Y at hQ0 ⊢
    simp only [h_m, h_n] at *
    casesm* _ ∧ _
    field_simp
    push_cast
    ring

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_real_integer_exponents : rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.Holds .real := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.real FieldInterpretation.real_lt_ratCast_iff

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_complex_integer_exponents : rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.Holds .complex := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws_integer_exponents FieldInterpretation.complex FieldInterpretation.complex_lt_ratCast_iff

end

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
attribute [local simp] _root_.OSR.Rubi.rubi01_02_03_02Rule014XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction
  _root_.OSR.Rubi.rubi01_02_03_02Rule017XPowerTimesTrinomialPowerReduction _root_.OSR.Rubi.rubi01_02_03_02Rule020XPowerOverTrinomialReduction
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable [CharZero 𝕜]

omit [CharZero 𝕜] in
/-- 1.2.3.2 #18: lowering the exponent of `d x` by `2 n`. -/
theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.conditions
      rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.body
      rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.result rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "m" = m, env "n" = n, env
    "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, -, ⟨k, hk⟩, -, -, ⟨hc, hm⟩, -⟩ := hcs
  obtain rfl := (I.toInt?_eq _ _).1 hk
  obtain ⟨hX, ⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hX0 := K.ne_zero _ _ hX.self_of_nhds
  have hd := left_ne_zero_of_mul hX0
  have hT0 := K.ne_zero_of_ne_zero_or_powDefined_neg_one hT.self_of_nhds
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  have e1 : m + -(2 * (k : 𝕜)) = m + ((-(2 * k) : ℤ) : 𝕜) := by push_cast; ring
  have e2 : m + ((-(2 * k) : ℤ) : 𝕜) + 1 = m + ((-(2 * k) + 1 : ℤ) : 𝕜) := by push_cast; ring
  have e3 : 2 * (k : 𝕜) + -1 = ((2 * k + -1 : ℤ) : 𝕜) := by push_cast; ring
  have e4 : 2 * (k : 𝕜) = ((2 * k : ℤ) : 𝕜) := by push_cast; ring
  have hXi := hX.mono fun x h => K.shift_defined (d * x) m (-(2 * k)) h
  have hXj := hX.mono fun x h => e2 ▸ K.shift_defined (d * x) m (-(2 * k) + 1) h
  simp only [e1] at *
  refine ⟨⟨⟨hXi, hN⟩, ⟨hN, hN2⟩, hT⟩, fun Φ h1 => ⟨⟨⟨⟨e3 ▸ K.int_defined d _ hd, hXj⟩,
    Or.inl ⟨hc, hm⟩⟩, e4 ▸ K.int_defined d _ hd, Or.inl hc⟩, ?_⟩⟩
  refine ((((K.hasDerivAt_const_mul_pow_div hXj.self_of_nhds).const_mul _).mul_const _).add
    (h1.const_mul _).neg).congr_deriv ?_
  rw [K.pow_add_one _ hX0, K.pow_add_int _ _ _ hX0]
  rw [hx2] at hT0 ⊢
  rw [e3, e4]
  simp only [K.pow_int] at *
  have h5 : (d * t) ^ (-(2 * k)) * d ^ (2 * k) * (t ^ k) ^ 2 = 1 := by
    rw [zpow_neg, mul_zpow, ← zpow_natCast, ← zpow_mul, mul_comm k]
    have := zpow_ne_zero (2 * k) hd
    have := zpow_ne_zero (2 * k) ht
    push_cast
    field_simp
  rw [zpow_add₀ hd, zpow_neg_one]
  generalize (d * t) ^ (-(2 * k)) = Z at *
  generalize d ^ (2 * k) = D at *
  generalize t ^ k = Y at *
  generalize P.pow (d * t) m = X
  generalize m + ((-(2 * k) : ℤ) : 𝕜) + 1 = s at *
  trans X * (Z * D * Y ^ 2) * (a + b * Y + c * Y ^ 2)⁻¹
  · generalize hz : a + b * Y + c * Y ^ 2 = z at *
    field_simp
    subst hz
    ring
  · rw [h5, mul_one]

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_real : rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.HoldsForAllExponents .real :=
  rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts : rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.HoldsOffAllCuts .complex :=
  rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_complex : rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts

end

/-! Rules whose substitution is `y = x ^ n`. -/

end OSR.Rubi

/-! ## Rules proved by a record with the same or weaker conditions -/

theorem OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction_holds_complex_integer_exponents : rubi01_02_03_02Rule022XPowerOverTrinomialReduction.Holds .complex :=
  Calculus.CalculusRule.Holds.complex_of_stronger_conditions (r := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction, rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_complex_integer_exponents

theorem OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction_holds_complex : rubi01_02_03_02Rule022XPowerOverTrinomialReduction.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  Calculus.CalculusRule.HoldsOffAllCuts.complex_of_stronger_conditions (r := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction, rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.complex] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind
        | (intro e; have e1 := congrArg Complex.re e; have e2 := congrArg Complex.im e; norm_num at e1 e2; grind))
    rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_off_all_cuts

theorem OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction_holds_real : rubi01_02_03_02Rule022XPowerOverTrinomialReduction.HoldsForAllExponents .real := .of_off_all_cuts_real <|
  Calculus.CalculusRule.HoldsOffAllCuts.real_of_stronger_conditions (r := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction, rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      norm_num [FractionalPower.ConditionHoldsWithPowers, FractionalPower.DefinedWithPowers, FractionalPower.evalWithPowers, FractionalPower.PowerExtension.real, FractionalPower.PowerExtension.complex, Real.rpow_neg_one, Complex.cpow_neg_one, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_real.off_all_cuts_real

theorem OSR.Rubi.rubi01_02_03_02Rule022XPowerOverTrinomialReduction_holds_real_integer_exponents : rubi01_02_03_02Rule022XPowerOverTrinomialReduction.Holds .real :=
  Calculus.CalculusRule.Holds.real_of_stronger_conditions (r := rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate) rfl [(.ne (.app2 .mul (.var "c") (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.app2 .mul (.int (-1)) (.int 2)) (.var "n"))) (.int 1))) (.int 0))]
    (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction, rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate]) (by
      intro env h
      have h0 := h (.eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h1 := h (.ne (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h2 := h (.int (.var "n")) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h3 := h (.gt (.var "n") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h4 := h (.gt (.var "m") (.app2 .add (.app2 .mul (.int 2) (.var "n")) (.app2 .mul (.int (-1)) (.int 1)))) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h5 := h (.ne (.var "m") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      have h6 := h (.ne (.var "c") (.int 0)) (by simp [rubi01_02_03_02Rule022XPowerOverTrinomialReduction])
      norm_num [Condition.Holds, OSR.Defined, OSR.eval, OSR.Calculus.intValue?_zero, OSR.Calculus.intValue?_one, OSR.Calculus.intValue?_neg_one, OSR.Calculus.intValue?_ofNat, OSR.Calculus.intValue?_neg_ofNat, FieldInterpretation.real] at h0 h1 h2 h3 h4 h5 h6 ⊢ <;>
        (repeat' apply And.intro) <;> first
        | assumption
        | exact OSR.Calculus.add_one_ne_zero_of_nonint (by assumption)
        | exact OSR.Calculus.ne_neg_one_of_nonint (by assumption)
        | exact OSR.Calculus.add_one_ne_zero_of_half_int (by assumption)
        | grind)
    rubi01_02_03_02Rule022XPowerOverTrinomialReductionNondegenerate_holds_real_integer_exponents

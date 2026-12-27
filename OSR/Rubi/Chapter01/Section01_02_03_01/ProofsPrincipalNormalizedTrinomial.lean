module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
import OSR.FractionalPower.PrincipalValues.RulesFromTurnedBranch
import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsLocallyConstantFactor
import OSR.Toolkit.LocallyConstantMonomials

@[expose] public section

/-! # Normalized trinomial powers with a principal discriminant root -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

private theorem cpow_derivative_by_logSlope {f : ℂ → ℂ} {df t e : ℂ} (hf : HasDerivAt f df t)
    (he : PowerExtension.complex.powDefined (f t) e) :
    HasDerivAt (fun v => f v ^ e) (f t ^ e * (e * (df / f t))) t := by
  have L := PowerDerivativeLaws.complex
  have hn := L.ne_zero _ _ he
  refine ((L.deriv _ _ he).comp t hf).congr_deriv ?_
  change e * f t ^ (e - 1) * df = _
  rw [Complex.cpow_sub _ _ hn, Complex.cpow_one]
  ring

/-- A constant multiple of a product and the product have the same logarithmic slope. -/
theorem normalized_trinomial_weight_hasDerivAt_zero {Q A B : ℂ → ℂ} {a p t q' a' b' : ℂ} (j : ℤ)
    (hQ : HasDerivAt Q q' t) (hA : HasDerivAt A a' t) (hB : HasDerivAt B b' t)
    (hEq : ∀ᶠ v in 𝓝 t, Q v = a * A v * B v)
    (dQ : PowerExtension.complex.powDefined (Q t) (p - j)) (dA : PowerExtension.complex.powDefined (A t) (p - j))
    (dB : PowerExtension.complex.powDefined (B t) (p - j)) :
    HasDerivAt (fun v => a ^ j * Q v ^ (p - j) * ((A v ^ (p - j) * B v ^ (p - j))⁻¹)) 0 t := by
  have L := PowerDerivativeLaws.complex
  have q0 := L.ne_zero _ _ dQ
  have a0 := L.ne_zero _ _ dA
  have b0 := L.ne_zero _ _ dB
  have aq0 : A t ^ (p - j) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl a0)
  have bq0 : B t ^ (p - j) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl b0)
  have de := (((hA.const_mul a).fun_mul hB).congr_of_eventuallyEq hEq).unique hQ
  have eq : q' / Q t = a' / A t + b' / B t := by
    simpa only [div_eq_mul_inv] using logDeriv_of_eq_const_mul_product q0 a0 b0 (hEq.self_of_nhds) (by rw [← de]; ring)
  have d1 := cpow_derivative_by_logSlope hQ dQ
  have d2 := cpow_derivative_by_logSlope hA dA
  have d3 := cpow_derivative_by_logSlope hB dB
  refine ((d1.const_mul (a ^ j)).fun_mul ((d2.fun_mul d3).inv (mul_ne_zero aq0 bq0))).congr_deriv ?_
  simp only [eq, Pi.mul_apply, Pi.inv_apply]
  generalize A t ^ (p - ↑j) = X at *
  generalize B t ^ (p - ↑j) = Y at *
  field_simp
  ring

/-- The integer shift in the printed quotient cancels using the factored base, not a splitting of a complex power. -/
theorem normalized_trinomial_weight_mul {a Q A B p : ℂ} (j : ℤ)
    (h : Q = a * A * B) (hQ : Q ≠ 0) :
    a ^ j * Q ^ (p - j) * ((A ^ (p - j) * B ^ (p - j))⁻¹) * (A ^ p * B ^ p) = Q ^ p := by
  have hAB : a * A * B ≠ 0 := h ▸ hQ
  have hA := right_ne_zero_of_mul (left_ne_zero_of_mul hAB)
  have hB := right_ne_zero_of_mul hAB
  have h1 : A ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hA)
  have h2 : B ^ p ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hB)
  rw [Complex.cpow_sub _ _ hQ, Complex.cpow_sub _ _ hA, Complex.cpow_sub _ _ hB,
    Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast]
  have h3 : Q ^ j = a ^ j * A ^ j * B ^ j := by rw [h, mul_zpow, mul_zpow]
  field_simp [zpow_ne_zero j hA, zpow_ne_zero j hB]
  rw [h3]
  ring

/-- Both normalized factors leave their cuts together in arbitrarily small neighborhoods. -/
theorem frequently_normalized_trinomial_factors_off_cuts {t n u v : ℂ} (hn : n ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : ∀ᶠ w in 𝓝 t, PowerExtension.complex.powDefined w n) :
    ∃ᶠ w in 𝓝 t, ∀ᶠ z in 𝓝 w, 1 + u * z ^ n ∈ Complex.slitPlane ∧ 1 + v * z ^ n ∈ Complex.slitPlane := by
  have L := PowerDerivativeLaws.complex
  have H {w c : ℂ} (hw : PowerExtension.complex.powDefined w n) (hc : c ≠ 0) :
      ∃ d ≠ 0, HasDerivAt (fun z => 1 + c * z ^ n) d w := by
    have hn' : (w ^ (n - 1)) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (L.ne_zero _ _ hw))
    exact ⟨_, mul_ne_zero hc (mul_ne_zero hn hn'), ((L.deriv _ _ hw).const_mul c).const_add 1⟩
  have hN {w c : ℂ} (hw : PowerExtension.complex.powDefined w n) (h : 1 + c * w ^ n ∈ Complex.slitPlane) :
      ∀ᶠ z in 𝓝 w, 1 + c * z ^ n ∈ Complex.slitPlane :=
    (((L.deriv _ _ hw).const_mul c).const_add 1).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds h)
  obtain ⟨d, hd, hdu⟩ := H hx.self_of_nhds hu
  refine frequently_frequently_nhds.1 (((frequently_mem_slitPlane_of_hasDerivAt hdu hd).and_eventually hx.eventually_nhds).mono
    fun w hw => ?_)
  obtain ⟨e, he, hev⟩ := H hw.2.self_of_nhds hv
  exact ((frequently_mem_slitPlane_of_hasDerivAt hev he).and_eventually ((hN hw.2.self_of_nhds hw.1).and hw.2)).mono
    fun z hz => (hN hz.2.2 hz.2.1).and (hN hz.2.2 hz.1)

theorem normalized_trinomial_factorization {a b c s : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hs : s ^ 2 = b ^ 2 + -1 * 4 * a * c) (z : ℂ) :
    (b + s) ≠ 0 ∧ (b + -s) ≠ 0 ∧
      a + b * z + c * z ^ 2 = a * (1 + 2 * c * z * (b + s)⁻¹) * (1 + 2 * c * z * (b + -s)⁻¹) := by
  have hP : (b + s) * (b + -s) = 4 * a * c := by linear_combination -hs
  have hn : (b + s) * (b + -s) ≠ 0 := hP ▸ mul_ne_zero (mul_ne_zero (by norm_num) ha) hc
  have hp := left_ne_zero_of_mul hn
  have hm := right_ne_zero_of_mul hn
  refine ⟨hp, hm, ?_⟩
  field_simp
  linear_combination (b * z + c * z ^ 2) * hP

local macro "read_normalized_trinomial" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [rubi01_02_03_01Rule008TrinomialPowerRewriting,
    CalculusRule.restrictedBody, CalculusRule.bodyOffCuts, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith, Expr.varList, Expr.closed,
    FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_one, neg_one_mul,
    -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] $[$loc]?)

theorem inverse_two_ne_int (j : ℤ) : (2 : ℂ)⁻¹ ≠ j := by
  intro h
  have he : (1 : ℂ) = (j : ℂ) * 2 := (div_eq_iff (by norm_num)).1 (by simpa only [one_div] using h)
  have hj : (1 : ℤ) = j * 2 := by exact_mod_cast he
  omega

theorem inverse_two_toInt_empty (j : ℤ) : FieldInterpretation.complex.toInt? (2 : ℂ)⁻¹ ≠ some j :=
  fun h => inverse_two_ne_int j ((intValue?_eq_some_iff _ _).1 h)

theorem cpowDefined_add_neg_int {e z : ℂ} (h : PowerExtension.complex.powDefined z e) (j : ℤ) :
    PowerExtension.complex.powDefined z (e + -(j : ℂ)) := by
  rcases h with h | ⟨h, k, rfl⟩
  · exact .inl h
  · exact .inr ⟨h, k - j, by push_cast; ring⟩

set_option hygiene false in
local macro "normalized_factors" : tactic => `(tactic|
  (
   let s := FieldInterpretation.complex.root (env "b" ^ 2 + -(4 * env "a" * env "c")) 2
   let u : ℂ := 2 * env "c" * (env "b" + s)⁻¹
   let w : ℂ := 2 * env "c" * (env "b" + -s)⁻¹
   let A (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + s)⁻¹
   let B (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + -s)⁻¹
   have hsq : s ^ 2 = env "b" ^ 2 + -1 * 4 * env "a" * env "c" := by
     change ((env "b" ^ 2 + -(4 * env "a" * env "c")) ^ (2 : ℂ)⁻¹) ^ (2 : ℕ) = _
     rw [Complex.cpow_ofNat_inv_pow]; ring
   have hpoles := normalized_trinomial_factorization ha hcc hsq (0 : ℂ)))

set_option maxHeartbeats 500000 in
theorem rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_complex :
    rubi01_02_03_01Rule008TrinomialPowerRewriting.HoldsForAllExponentsWithHeads
      rubi01_02_03_01Rule008TrinomialPowerRewriting.heads .complex := by
  refine ⟨rubi01_02_03_01Rule008TrinomialPowerRewriting_holds_off_all_cuts.1,
    fun E _ => ⟨?_, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  · intro _ env hc t hF
    have hC := hc
    simp only [rubi01_02_03_01Rule008TrinomialPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_normalized_trinomial at hC hF ⊢
    obtain ⟨_, _, hroot, ha, hcc, hn⟩ := hC
    normalized_factors
    have hu : u ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcc) (inv_ne_zero hpoles.1)
    have hw : w ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcc) (inv_ne_zero hpoles.2.1)
    have hx : ∀ᶠ v in 𝓝 t, PowerExtension.complex.powDefined v (env "n") := hF.mono fun _ h => h.1.1
    refine ((frequently_normalized_trinomial_factors_off_cuts hn hu hw hx).and_eventually hF.eventually_nhds).mono
      fun r hr => (hr.1.and hr.2).mono fun v hv => ?_
    have hA : A v ∈ Complex.slitPlane := by convert hv.1.1 using 2; dsimp [A, u]; ring
    have hB : B v ∈ Complex.slitPlane := by convert hv.1.2 using 2; dsimp [B, w]; ring
    exact ⟨⟨hv.2, ⟨hv.2.1.1, hroot, hpoles.2.1⟩, .inr (.inl hB)⟩,
      ⟨hv.2.1.1, hroot, hpoles.1⟩, .inr (.inl hA)⟩
  · intro env hc t hF
    have hC := hc
    simp only [rubi01_02_03_01Rule008TrinomialPowerRewriting,
      List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
    read_normalized_trinomial at hC hF ⊢
    obtain ⟨⟨hk, j, hj⟩, hn, hroot, ha, hcc, _⟩ := hC
    have ej : E.fn "k" [env "p"] = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hj
    normalized_factors
    rw [hn] at hF ⊢
    simp only [inverse_two_toInt_empty, inverse_two_ne_int, false_and, and_false, exists_false, or_false, false_or] at hF
    let Q (v : ℂ) := env "a" + env "b" * v ^ env "n" + env "c" * v ^ (2 * env "n")
    have L := PowerDerivativeLaws.complex
    have facts : ∀ᶠ v in 𝓝 t, PowerExtension.complex.powDefined v (env "n") ∧
        PowerExtension.complex.powDefined v (2 * env "n") ∧ PowerExtension.complex.powDefined (Q v) (env "p") ∧
        A v ∈ Complex.slitPlane ∧ B v ∈ Complex.slitPlane := hF.mono fun _ h =>
      ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.2.2, h.1.2.2⟩
    have factor : ∀ᶠ v in 𝓝 t, Q v = env "a" * A v * B v := facts.mono fun v hv => by
      have hx := L.ne_zero _ _ hv.1
      dsimp only [Q, A, B]
      rw [two_mul, Complex.cpow_add _ _ hx, ← pow_two]
      exact (normalized_trinomial_factorization ha hcc hsq (v ^ env "n")).2.2
    refine ⟨facts.mono (fun v hv => ?_), ?_⟩
    · exact ⟨⟨⟨hv.1, hroot, hpoles.1⟩, .inl hv.2.2.2.1⟩,
        ⟨⟨hv.1, hroot, hpoles.2.1⟩, .inl hv.2.2.2.2⟩⟩
    · intro Φ hΦ
      refine ⟨facts.mono (fun v hv => ?_), ?_⟩
      · have hA : A v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
            (.inl (Complex.slitPlane_ne_zero hv.2.2.2.1))
        have hB : B v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr
            (.inl (Complex.slitPlane_ne_zero hv.2.2.2.2))
        exact ⟨⟨⟨hk, ha⟩, ⟨hv.1, hv.2.1⟩, hk, (by rw [ej]; exact cpowDefined_add_neg_int hv.2.2.1 j)⟩,
          ⟨⟨⟨hv.1, hroot, hpoles.1⟩, hk, .inl hv.2.2.2.1⟩,
            ⟨⟨hv.1, hroot, hpoles.2.1⟩, hk, .inl hv.2.2.2.2⟩⟩, .inl (mul_ne_zero hA hB)⟩
      · have ht := facts.self_of_nhds
        have dh := L.deriv _ _ ht.1
        have dA := ((((dh.const_mul (2 * env "c")).mul_const (env "b" + s)⁻¹)).const_add 1)
        have dB := ((((dh.const_mul (2 * env "c")).mul_const (env "b" + -s)⁻¹)).const_add 1)
        have dQ := ((dA.const_mul (env "a")).fun_mul dB).congr_of_eventuallyEq factor
        have dW := normalized_trinomial_weight_hasDerivAt_zero j dQ dA dB factor
          (show PowerExtension.complex.powDefined (Q t) (env "p" - j) from cpowDefined_add_neg_int ht.2.2.1 j)
          (.inl ht.2.2.2.1) (.inl ht.2.2.2.2)
        simp only [ej, Complex.cpow_intCast, ← sub_eq_add_neg, ← mul_inv_rev]
        change HasDerivAt (Φ "I1") (A t ^ env "p" * B t ^ env "p") t at hΦ
        refine (dW.fun_mul hΦ).congr_deriv ?_
        rw [zero_mul, zero_add]
        exact normalized_trinomial_weight_mul j factor.self_of_nhds (L.ne_zero _ _ ht.2.2.1)

/-- With `a = c = x = 1` and `b = 0`, the discriminant is `-4`. -/
theorem rubi01_02_03_01Rule008TrinomialPowerRewriting_instance :
    let r := rubi01_02_03_01Rule008TrinomialPowerRewriting
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi01_02_03_01Rule008TrinomialPowerRewriting.heads ∧
      let env : String → ℂ := fun k => if k = "b" then 0 else if k = "n2" then 2 else 1
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables env r.body := by
  let E : HeadInterpretation ℂ := { FieldInterpretation.complex.ext with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_02_03_01Rule008TrinomialPowerRewriting.heads :=
    fun _ h => False.elim (List.not_mem_nil h)
  refine ⟨E, hE, ?_⟩
  read_normalized_trinomial
  norm_num [E, Complex.slitPlane, intValue?_eq_some_iff]

end OSR.Rubi

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedLocallyConstantFactor
public import OSR.Toolkit.IntegralCutPointInstances
import OSR.Toolkit.ComplexSquareRoots
import OSR.Toolkit.IntegralProportionalPowers
import OSR.Toolkit.LocallyConstantMonomials
import OSR.Toolkit.LocallyConstantSlope
import OSR.Toolkit.PowerIdentities

@[expose] public section

/-! # Removing the cuts of factored trinomial powers -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The normalized linear factor powers need no slit when their order is integral. -/
def rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder : CalculusRule :=
  { rubi01_02_03_01Rule008TrinomialPowerRewriting with
    id := "integration.rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder"
    conditions := [.int (.var "p"),
      .int (.fn "k" (.args [(.var "p")])),
      .eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .defined (.app2 .root (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c"))) (.int 2)),
      .ne (.var "a") (.int 0),
      .ne (.var "c") (.int 0)]
    offCutComplex := [] }

noncomputable def rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads : List HeadSemantics := rubi01_02_03_01Rule008TrinomialPowerRewriting.heads

set_option maxHeartbeats 800000 in
theorem rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder_holds_off_all_cuts :
    CalculusRule.HoldsOffAllCutsWithHeads rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder .complex := by
  refine ⟨by simp [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads, rubi01_02_03_01Rule008TrinomialPowerRewriting.heads, AllHeadsHaveMeaning], fun E _ => ?_⟩
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  have L : InterpretationLaws I P := InterpretationLaws.complexWithHeads E
  refine L.rewriting_holds_of_logarithmic_derivative _ (by rfl) (by decide) fun env hc x hN => ?_
  have hF := hN.self_of_nhds
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder] at hc hF ⊢
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at hF ⊢
  have qd := L.termIsDefined_of_defined hc.2.2.2.1
  slope_values [rubi01_02_03_01Rule008TrinomialPowerRewriting] at qd
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "n2" = n2, env "p" = p at *
  generalize I.ext.fn "k" [p] = K1 at *
  obtain ⟨ho, q1, q2, q3, q4, q5⟩ := hc
  obtain ⟨k0, j, hj⟩ := q1
  subst hj
  obtain rfl := q2
  have s2 := L.root_sq _ qd
  generalize I.root (b ^ 2 + -1 * 4 * a * c) 2 = s at *
  have hT : P.powDefined (a + b * P.pow x n + c * P.pow x (2 * n)) p := by grind
  have pr : (b + s) * (b + -1 * s) = 4 * a * c := by linear_combination -s2
  have a0 : a ≠ 0 := by grind
  have h0 : c ≠ 0 := by grind
  have pn : (b + s) * (b + -1 * s) ≠ 0 := pr ▸ mul_ne_zero (mul_ne_zero (by norm_num) a0) h0
  have b1 := left_ne_zero_of_mul pn
  have b2 := right_ne_zero_of_mul pn
  have h1 := mul_inv_cancel₀ b1
  have h2 := mul_inv_cancel₀ b2
  have p1 : 4 * a * c * ((b + s)⁻¹ * (b + -1 * s)⁻¹) = 1 := by
    linear_combination (b + s) * (b + s)⁻¹ * h2 + h1 - (b + s)⁻¹ * (b + -1 * s)⁻¹ * pr
  have p2 : 2 * a * c * ((b + s)⁻¹ + (b + -1 * s)⁻¹) = b := by
    linear_combination -2 * a * c * (b + s)⁻¹ * h2 - 2 * a * c * (b + -1 * s)⁻¹ * h1 + b * p1
  have dx : P.powDefined x n := by grind
  have hX := L.pow_two_mul dx
  have dxx := (L.alg.mul_int x n 2 dx).1
  rw [show n * ((2 : ℤ) : ℂ) = 2 * n by push_cast; ring] at dxx
  obtain ⟨dx1, -⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-1) (n + -1) dx dx (by push_cast; ring)
  have hy := (L.alg.add x (n + -1) n dx1 dx).2
  rw [show n + -1 + n = 2 * n + -1 by ring] at hy
  have ev : a + b * P.pow x n + c * P.pow x (2 * n) = a * (1 + 2 * c * P.pow x n * (b + s)⁻¹) *
      (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) := by
    rw [hX]
    linear_combination -P.pow x n * p2 - c * P.pow x n ^ 2 * p1
  have hU := L.proportional_pow_defined_of_int ho hT (by
    rw [ev]; ring : a + b * P.pow x n + c * P.pow x (2 * n) =
      (a * (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹)) * (1 + 2 * c * P.pow x n * (b + s)⁻¹))
  have hV := L.proportional_pow_defined_of_int ho hT ev
  have t0 := L.pow.ne_zero _ _ hT
  have u0 := L.pow.ne_zero _ _ hU
  have v0 := L.pow.ne_zero _ _ hV
  obtain ⟨m1, g1⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hU hU (by push_cast; ring)
  obtain ⟨m2, g2⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hV hV (by push_cast; ring)
  obtain ⟨m3, g3⟩ := L.alg.pow_eq_pow_mul_pow_mul_zpow L.pow 1 0 (-j) (p + -1 * j) hT hT (by push_cast; ring)
  have m4 := L.pow.int_defined a j (by grind)
  have ej : (a + b * P.pow x n + c * P.pow x (2 * n)) ^ j = a ^ j *
      (1 + 2 * c * P.pow x n * (b + s)⁻¹) ^ j * (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) ^ j := by
    rw [ev, mul_zpow, mul_zpow]
  refine ⟨by grind, by grind, ?_, ?_⟩
  · rw [hy]
    have s := logDeriv_of_eq_const_mul_product (u' := b * (n * P.pow x (n + -1)) + c *
      (2 * n * (P.pow x (n + -1) * P.pow x n))) (v' := 2 * c * (n * P.pow x (n + -1)) * (b + s)⁻¹)
      (w' := 2 * c * (n * P.pow x (n + -1)) * (b + -1 * s)⁻¹) t0 u0 v0 ev (by
        linear_combination -(n * P.pow x (n + -1)) * p2 - 2 * c * P.pow x n * (n * P.pow x (n + -1))
          * p1)
    linear_combination (p + -1 * j) * s
  · have n1 := L.pow_ne hU
    have n2 := L.pow_ne hV
    have n3 := zpow_ne_zero j u0
    have n4 := zpow_ne_zero j v0
    have n5 := zpow_ne_zero j a0
    rw [g1, g2, g3, L.pow.pow_int]
    simp only [zpow_neg, zpow_zero, zpow_one, mul_one]
    rw [ej]
    generalize P.pow (1 + 2 * c * P.pow x n * (b + s)⁻¹) p = y1 at *
    generalize P.pow (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) p = y2 at *
    generalize (1 + 2 * c * P.pow x n * (b + s)⁻¹) ^ j = y3 at *
    generalize (1 + 2 * c * P.pow x n * (b + -1 * s)⁻¹) ^ j = y4 at *
    generalize a ^ j = y5 at *
    field_simp

private theorem normalized_trinomial_factorization {a b c s : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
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
  simp [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder,
    rubi01_02_03_01Rule008TrinomialPowerRewriting, ConditionHoldsWithPrincipalValues,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, HasValueOffCuts, ArgumentsHaveValuesOffCuts,
    evalWithPowers, evalArgumentsWithPowers, Expr.args, Expr.variesWith, Expr.varList, Expr.closed,
    FieldInterpretation.withHeadInterpretation, Function.update, PrincipalDomain.complex,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, PowerExtension.complexWithHeads, PowerExtension.complex,
    assignmentWithIntegralValues, Complex.cpow_natCast, Complex.cpow_neg, Complex.cpow_one, neg_one_mul,
    -eventually_and, -eventually_const, -mul_eq_zero, -Complex.cpow_eq_zero_iff] $[$loc]?)

/-- At integer orders the quotient of powers is the constant `a ^ p`, also for a negative discriminant. -/
theorem rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder_holds_complex :
    rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.HoldsForAllExponentsWithHeads
      rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads .complex := by
  refine ⟨rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder_holds_off_all_cuts.1,
    fun E _ => ⟨fun h => absurd rfl h, ⟨fun _ _ _ _ _ h => False.elim (List.not_mem_nil h), ?_⟩⟩⟩
  intro env hc t hF
  have hC := hc
  simp only [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hC
  read_normalized_trinomial at hC hF ⊢
  obtain ⟨⟨p, hp⟩, ⟨hk, j, hj⟩, hn, hroot, ha, hcc⟩ := hC
  have ep : env "p" = (p : ℂ) := (intValue?_eq_some_iff _ _).1 hp
  have ej : E.fn "k" [env "p"] = (j : ℂ) := (intValue?_eq_some_iff _ _).1 hj
  have eqjp : env "p" + -E.fn "k" [env "p"] = ((p - j : ℤ) : ℂ) := by rw [ej, ep]; push_cast; ring
  rw [hn] at hF ⊢
  let Q (v : ℂ) := env "a" + env "b" * v ^ env "n" + env "c" * v ^ (2 * env "n")
  let s := FieldInterpretation.complex.root (env "b" ^ 2 + -(4 * env "a" * env "c")) 2
  let A (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + s)⁻¹
  let B (v : ℂ) := 1 + 2 * env "c" * v ^ env "n" * (env "b" + -s)⁻¹
  have hsq : s ^ 2 = env "b" ^ 2 + -1 * 4 * env "a" * env "c" := by
    dsimp only [s]
    change ((env "b" ^ 2 + -(4 * env "a" * env "c")) ^ (2 : ℂ)⁻¹) ^ (2 : ℕ) = _
    rw [Complex.cpow_ofNat_inv_pow]
    ring
  have hpoles := normalized_trinomial_factorization ha hcc hsq (0 : ℂ)
  have L := PowerDerivativeLaws.complex
  have facts : ∀ᶠ v in 𝓝 t, Q v ≠ 0 ∧ A v ≠ 0 ∧ B v ≠ 0 ∧ Q v = env "a" * A v * B v := hF.mono fun v hv => by
    have hx := L.ne_zero v (env "n") hv.1.1
    have hq := L.ne_zero (Q v) (env "p") hv.2
    have h := (normalized_trinomial_factorization ha hcc hsq (v ^ env "n")).2.2
    have e : Q v = env "a" * A v * B v := by
      dsimp only [Q, A, B]; rw [two_mul, Complex.cpow_add _ _ hx, ← pow_two]; exact h
    have h' : env "a" * A v * B v ≠ 0 := e ▸ hq
    exact ⟨hq, right_ne_zero_of_mul (left_ne_zero_of_mul h'), right_ne_zero_of_mul h', e⟩
  have hvalue : ∀ᶠ v in 𝓝 t, env "a" ^ E.fn "k" [env "p"] * Q v ^ (env "p" + -E.fn "k" [env "p"]) *
      (((B v ^ (env "p" + -E.fn "k" [env "p"])))⁻¹ * ((A v ^ (env "p" + -E.fn "k" [env "p"])))⁻¹) =
        env "a" ^ p := facts.mono fun v hv => by
    rw [eqjp, ej, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast,
      hv.2.2.2, mul_zpow, mul_zpow]
    field_simp [zpow_ne_zero _ hv.2.1, zpow_ne_zero _ hv.2.2.1]
    rw [← zpow_add₀ ha]
    congr 1; omega
  refine ⟨(hF.and facts).mono (fun v hv => ?_), ?_⟩
  · exact ⟨⟨⟨hv.1.1.1, hroot, hpoles.1⟩, .inr ⟨hv.2.2.1, p, ep⟩⟩,
      ⟨⟨hv.1.1.1, hroot, hpoles.2.1⟩, .inr ⟨hv.2.2.2.1, p, ep⟩⟩⟩
  · intro Φ hΦ
    refine ⟨(hF.and facts).mono (fun v hv => ?_), ?_⟩
    · have hA : A v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hv.2.2.1)
      have hB : B v ^ (env "p" + -E.fn "k" [env "p"]) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hv.2.2.2.1)
      exact ⟨⟨⟨hk, ha⟩, hv.1.1, hk, .inr ⟨hv.2.1, p - j, eqjp⟩⟩,
        ⟨⟨⟨hv.1.1.1, hroot, hpoles.1⟩, hk, .inr ⟨hv.2.2.1, p - j, eqjp⟩⟩,
        ⟨⟨hv.1.1.1, hroot, hpoles.2.1⟩, hk, .inr ⟨hv.2.2.2.1, p - j, eqjp⟩⟩⟩, .inl (mul_ne_zero hA hB)⟩
    · change HasDerivAt (Φ "I1") (A t ^ env "p" * B t ^ env "p") t at hΦ
      refine ((hΦ.const_mul (env "a" ^ p)).congr_of_eventuallyEq (hvalue.mono fun v hv => ?_)).congr_deriv ?_
      · dsimp only; rw [hv]
      · change env "a" ^ p * (A t ^ env "p" * B t ^ env "p") = Q t ^ env "p"
        rw [ep, Complex.cpow_intCast, Complex.cpow_intCast, Complex.cpow_intCast, facts.self_of_nhds.2.2.2,
          mul_zpow, mul_zpow, mul_assoc]

/-- With `a = c = x = 1` and `b = 0`, the discriminant is `-4`. -/
theorem integral_normalized_negative_discriminant_instance :
    let r := rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder
    ∃ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads ∧
      let env : String → ℂ := fun k => if k = "b" then 0 else if k = "n2" then 2 else 1
      (∀ c ∈ r.conditions, ConditionHoldsWithPrincipalValues (FieldInterpretation.complex.withHeadInterpretation E)
        (PowerExtension.complexWithHeads E) .complex env c) ∧
      HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
        .complex r.varyingVariables env r.body := by
  let E : HeadInterpretation ℂ := { FieldInterpretation.complex.ext with fn := fun _ _ => 0, fnDefined := fun _ _ => True }
  have hE : E.Admits HeadSemantics.complex rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder.heads :=
    fun _ h => False.elim (List.not_mem_nil h)
  refine ⟨E, hE, ?_⟩
  read_normalized_trinomial
  norm_num [E, Complex.slitPlane, intValue?_eq_some_iff]

def integralFactoredQuadraticSample (s : String) : ℂ := if s = "b" then -5 else if s = "c" then 6 else if s = "n2" then 2 else 1

theorem rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder_instance :
    IntegralCutPointInstance rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder rubi01_02_03_01Rule008TrinomialPowerRewriting.offCutComplex.head! integralFactoredQuadraticSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder, rubi01_02_03_01Rule008TrinomialPowerRewriting]
  all_goals norm_num [integralFactoredQuadraticSample, intValue?_eq_some_iff, complex_sqrt_one]
  exact ⟨1, by norm_num⟩

theorem rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder_second_cut_instance :
    IntegralCutPointInstance rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder rubi01_02_03_01Rule008TrinomialPowerRewriting.offCutComplex[1]! integralFactoredQuadraticSample 1 := by
  apply integral_cut_point_instance_of_defined (by analytic_power_expression)
  all_goals integral_cut_point_values [rubi01_02_03_01Rule008TrinomialPowerRewritingIntegralNormalizedOrder, rubi01_02_03_01Rule008TrinomialPowerRewriting]
  all_goals norm_num [integralFactoredQuadraticSample, intValue?_eq_some_iff, complex_sqrt_one]
  exact ⟨1, by norm_num⟩

end OSR.Rubi

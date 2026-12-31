module

public import OSR.FractionalPower.PrincipalValues.Statement
import Mathlib.Tactic.TypeStar
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.FactoredSubstitution
import OSR.Toolkit.LocallyConstantBases
import OSR.Toolkit.QuotientByRoot
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.RealPowers
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers

@[expose] public section

namespace OSR.RubiExtension.Trinomials.SharedFactor

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def add (a b : Expr) : Expr := .app2 .add a b
def mul (a b : Expr) : Expr := .app2 .mul a b
def neg (a : Expr) : Expr := mul (.int (-1)) a
def a : Expr := .var "a"
def b : Expr := .var "b"
def c : Expr := .var "c"
def d : Expr := .var "d"
def e : Expr := .var "e"
def x : Expr := .var "x"
def p : Expr := .var "p"
def xSquared : Expr := .pow x (.int 2)
def binomial : Expr := add d (mul e xSquared)
def quartic : Expr := add (add a (mul b xSquared)) (mul c (.pow x (.int 4)))
def otherFactor : Expr := add (add (mul b e) (neg (mul c d))) (mul (mul c e) xSquared)
def remainder : Expr := add (add (mul a (.pow e (.int 2))) (neg (mul (mul b d) e))) (mul (mul c d) d)
def source : Expr := mul binomial (.pow quartic p)
def target (U V : Expr) : Expr := mul (.pow U (add p (.int 1))) (.pow V p)
def written (suffix : String) (U V : Expr) (cs : List Condition) (cuts : List Expr) : CalculusRule where
  id := "integration.rubiExtension01_02_02_03SharedFactor" ++ suffix
  x := "x"
  shape := .antiderivRec
  body := source
  result := mul (mul source (.pow (target U V) (.int (-1)))) (.var "I1")
  integrals := [("I1", target U V)]
  independent := ["a", "b", "c", "d", "e", "p"]
  conditions := [.ne e (.int 0), .eq remainder (.int 0)] ++ cs
  offCutComplex := cuts
  priority := 100000
  description := "Absorb an even quadratic factor into a shared power of the quartic"
  provenance := ⟨.derived, []⟩

/-- The locally constant quotient keeps the sign of the original linear factor of the
polynomial in `x²`, while the residual uses positive powers of its absolute bases. -/
def realRule : CalculusRule := written "Real" (.app1 .abs binomial) (.app1 .abs otherFactor) [] []

/-- The locally constant quotient keeps the phase of the original quartic power on the
joint principal chart, while the residual raises the order of the shared factor by one. -/
def complexRule : CalculusRule := written "Complex" binomial otherFactor [.ne c (.int 0)] [binomial, otherFactor]

/-- With a nonnegative complementary binomial, the shared factor has the
same sign as the source quartic wherever defined, so neither base needs `Abs`. -/
def positiveRealRule : CalculusRule :=
  written "PositiveReal" binomial otherFactor
    [.ge (add (mul b e) (neg (mul c d))) (.int 0), .ge (mul c e) (.int 0)] []

def evenQuartic : Expr := add a (mul c (.pow x (.int 4)))
def evenIntercept : Expr := neg (mul c d)
def evenComplement : Expr := add evenIntercept (mul (mul c e) xSquared)
def evenRemainder : Expr := add (mul a (.pow e (.int 2))) (mul (mul c d) d)
def evenSource : Expr := mul binomial (.pow evenQuartic p)

/-- The constant ratio extracts the positive scale of the factorization;
the complementary intercept and slope keep its literal base positive. -/
def positiveEvenRule : CalculusRule :=
  let N := target binomial evenComplement
  { written "PositiveEvenReal" binomial evenComplement [] [] with
    body := evenSource
    result := mul (mul evenSource (.pow N (.int (-1)))) (.var "I1")
    independent := ["a", "c", "d", "e", "p"]
    conditions := [.ne e (.int 0), .eq evenRemainder (.int 0),
      .ge evenIntercept (.int 0), .ge (mul c e) (.int 0)] }

/-- The quotient restores the phase of the unsplit biquadratic on the
joint principal chart of its two literal factors. -/
def biquadraticFactorComplex : CalculusRule :=
  let N := target binomial evenComplement
  { written "Complex" binomial evenComplement [] [binomial, evenComplement] with
    id := "integration.rubiExtension01_02_02_03SharedBiquadraticFactorComplex"
    body := evenSource
    result := mul (mul evenSource (.pow N (.int (-1)))) (.var "I1")
    independent := ["a", "c", "d", "e", "p"]
    conditions := [.ne e (.int 0), .eq evenRemainder (.int 0)] }

/-- If the shared factor is nonnegative, the complementary factor has
the sign of the source quartic, and the constant scale is `1/e²`. -/
def positiveSharedRule : CalculusRule :=
  written "PositiveShared" binomial otherFactor [.ge d (.int 0), .ge e (.int 0)] []

def reversedBinomial : Expr := add (neg d) (mul (neg e) xSquared)
def reversedComplement : Expr :=
  add (neg (add (mul b e) (neg (mul c d)))) (mul (neg (mul c e)) xSquared)

/-- Negating both factors for a nonpositive complement preserves their
product, and the multiplier includes the sign of the original numerator. -/
def negativeComplementRule : CalculusRule :=
  written "NegativeComplement" reversedBinomial reversedComplement
    [.ge (.int 0) (add (mul b e) (neg (mul c d))), .ge (.int 0) (mul c e)] []

theorem split_eq {K : Type*} [Field K] {a b c d e : K}
    (he : e ≠ 0) (h : a * e ^ 2 + -1 * (b * d * e) + c * d * d = 0) (x : K) :
    a + b * x ^ 2 + c * x ^ 4 = (e ^ 2)⁻¹ *
      ((d + e * x ^ 2) * (b * e + -1 * (c * d) + c * e * x ^ 2)) := by
  field_simp [he]
  linear_combination h

private theorem bin_deriv {K : Type*} [NontriviallyNormedField K] (a b x : K) :
    HasStrictDerivAt (fun z : K => a + b * z ^ 2) (b * (2 * x)) x := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    ((hasStrictDerivAt_pow 2 x).const_mul b).const_add a

private theorem cancel {K : Type*} [Field K] {w : K} (hw : w ≠ 0) (z : K) :
    (z * w⁻¹) * w = z := by field_simp

theorem realRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] realRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let laws := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t hF => ?_
  simp only [realRule, written, source, target, a, b, c, d, e, p, x, xSquared, binomial, quartic, otherFactor, remainder, add, mul, neg,
    List.append_nil] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at hc hF ⊢
  let Q := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℝ => d + e * x ^ 2
  let V := fun x : ℝ => b * e + -1 * (c * d) + c * e * x ^ 2
  have hpow := laws.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) hF
  have hQ := split_eq hc.1 hc.2
  have h := eventually_pow_div_mul_abs_pow_eq E (Q := Q) (U := U) (V := V) (p := p)
    (inv_ne_zero (pow_ne_zero _ hc.1))
    (hpow.mono fun x hx => ⟨hQ x, bin_deriv _ _ x, bin_deriv _ _ x, hx⟩) 1
  have hn : U t ≠ 0 := by
    have hh := laws.pow.ne_zero _ _ h.self_of_nhds.1
    simpa only [abs_ne_zero] using hh
  obtain ⟨σ, hσ, hs⟩ := exists_sign_eventually_abs_eq_mul
    (show ContinuousAt U t by dsimp [U]; fun_prop) hn
  let M (x : ℝ) := P.pow |U x| p * P.pow |V x| p
  let N (x : ℝ) := P.pow |U x| (p + 1) * P.pow |V x| p
  let K := σ * (P.pow (Q t) p * (M t)⁻¹)
  refine ⟨K, ?_⟩
  filter_upwards [h, hs] with x ⟨hu, hv, hk⟩ ⟨hux, hsign⟩ hx
  have hu' := laws.powDefined_add_one_iff.2 hu
  have hN : N x ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu') (laws.alg.ne_zero _ _ hv)
  have hsign' : U x = σ * |U x| := by rw [hsign, ← mul_assoc, hσ, one_mul]
  have hnEq : N x = |U x| * M x := by
    dsimp [N, M]
    rw [laws.pow_add_one (abs_ne_zero.2 hux)]
    ring
  have hRatio : U x * P.pow (Q x) p * (N x)⁻¹ = K := by
    have hk' : P.pow (Q x) p * (M x)⁻¹ = P.pow (Q t) p * (M t)⁻¹ := by
      simpa only [M, one_mul, P] using hk
    nth_rw 1 [hsign']
    rw [hnEq, mul_inv_rev]
    change _ = σ * (P.pow (Q t) p * (M t)⁻¹)
    rw [← hk']
    field_simp [abs_ne_zero.2 hux]
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and,
    laws.pow.pow_neg_one, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hx ⊢
  refine ⟨⟨hu', hv⟩, ⟨hx, ⟨hu', hv⟩, hN⟩, hRatio, ?_⟩
  change K * N x = U x * P.pow (Q x) p
  rw [← hRatio]
  exact cancel hN _

private theorem direct_factor_values (E : HeadInterpretation ℝ) {S Q U V q : ℝ}
    (hS : 0 < S) (hQ : Q = S * (U * V))
    (hp : (PowerExtension.realWithHeads E).powDefined Q q) (hpos : 0 < U ∨ 0 < V) :
    let P := PowerExtension.realWithHeads E
    P.powDefined U (q + 1) ∧ P.powDefined V q ∧
      U * P.pow Q q = S ^ q * (P.pow U (q + 1) * P.pow V q) := by
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  rcases hpos with hU | hV
  · have eqQ : Q = (S * U) * V := hQ.trans (by ring)
    have h : RealPowerIsDefined ((S * U) * V) q :=
      (real_pow_defined_iff _ _).1 (show PowerExtension.real.powDefined _ q from eqQ ▸ hp)
    obtain ⟨hv, hvEq⟩ := h.const_mul (.inr (mul_pos hS hU))
    refine ⟨.inl hU, (real_pow_defined_iff _ _).2 hv, ?_⟩
    change U * P.pow Q q = S ^ q * (P.pow U (q + 1) * P.pow V q)
    rw [L.pow_add_one hU.ne']
    change U * Q ^ q = S ^ q * (U ^ q * U * V ^ q)
    rw [eqQ, hvEq, Real.mul_rpow hS.le hU.le]
    ring
  · have eqQ : Q = (S * V) * U := hQ.trans (by ring)
    have h : RealPowerIsDefined ((S * V) * U) q :=
      (real_pow_defined_iff _ _).1 (show PowerExtension.real.powDefined _ q from eqQ ▸ hp)
    obtain ⟨hu, huEq⟩ := h.const_mul (.inr (mul_pos hS hV))
    refine ⟨L.powDefined_add_one_iff.2 ((real_pow_defined_iff _ _).2 hu), .inl hV, ?_⟩
    change U * P.pow Q q = S ^ q * (P.pow U (q + 1) * P.pow V q)
    rw [L.pow_add_one hu.ne_zero]
    change U * Q ^ q = S ^ q * (U ^ q * U * V ^ q)
    rw [eqQ, huEq, Real.mul_rpow hS.le hV.le]
    ring

theorem positiveRealRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveRealRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let laws := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [positiveRealRule, written, source, target, a, b, c, d, e, p, x, xSquared, binomial, quartic,
    otherFactor, remainder, add, mul, neg, List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ⊢

  obtain ⟨he, hrem, hv₀, hv₂⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨S ^ q, Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := env "d" + env "e" * v ^ 2
  let V := env "b" * env "e" + -1 * (env "c" * env "d") + env "c" * env "e" * v ^ 2
  have hp : P.powDefined Q q := hv
  have eqQ : Q = S * (U * V) := split_eq he hrem v
  have hV₀ : 0 ≤ V := add_nonneg (hv₀.elim le_of_lt (fun h => le_of_eq h.symm))
    (mul_nonneg (hv₂.elim le_of_lt (fun h => le_of_eq h.symm)) (sq_nonneg v))
  have hV : 0 < V := lt_of_le_of_ne hV₀ (fun h => laws.pow.ne_zero _ _ hp (by rw [eqQ, ← h, mul_zero, mul_zero]))
  obtain ⟨hu, hdv, hpull⟩ := direct_factor_values E hS eqQ hp (Or.inr hV)
  have hN : P.pow U (q + 1) * P.pow V q ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu) (laws.alg.ne_zero _ _ hdv)
  refine ⟨⟨hu, hdv⟩, ⟨hv, ⟨hu, hdv⟩, hN⟩, ?_, ?_⟩
  · change (U * P.pow Q q) * (P.pow U (q + 1) * P.pow V q)⁻¹ = S ^ q
    rw [hpull, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hN]
  · exact hpull.symm

theorem positiveEvenRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveEvenRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let laws := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [positiveEvenRule, written, evenSource, target, a, c, d, e, p, x, xSquared, binomial, evenQuartic,
    evenComplement, evenRemainder, evenIntercept, add, mul, neg, List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ⊢

  obtain ⟨he, hrem, hv₀, hv₂⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨S ^ q, Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "c" * v ^ 4
  let U := env "d" + env "e" * v ^ 2
  let V := -1 * (env "c" * env "d") + env "c" * env "e" * v ^ 2
  have hp : P.powDefined Q q := hv
  have eqQ : Q = S * (U * V) := by
    simpa only [zero_mul, neg_zero, add_zero, zero_add] using
      split_eq (b := 0) he (by simpa using hrem) v
  have hV₀ : 0 ≤ V := add_nonneg (hv₀.elim le_of_lt (fun h => le_of_eq h.symm))
    (mul_nonneg (hv₂.elim le_of_lt (fun h => le_of_eq h.symm)) (sq_nonneg v))
  have hV : 0 < V := lt_of_le_of_ne hV₀ (fun h => laws.pow.ne_zero _ _ hp (by rw [eqQ, ← h, mul_zero, mul_zero]))
  obtain ⟨hu, hdv, hpull⟩ := direct_factor_values E hS eqQ hp (Or.inr hV)
  have hN : P.pow U (q + 1) * P.pow V q ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu) (laws.alg.ne_zero _ _ hdv)
  refine ⟨⟨hu, hdv⟩, ⟨hv, ⟨hu, hdv⟩, hN⟩, ?_, ?_⟩
  · change (U * P.pow Q q) * (P.pow U (q + 1) * P.pow V q)⁻¹ = S ^ q
    rw [hpull, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hN]
  · exact hpull.symm

theorem positiveSharedRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveSharedRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let laws := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [positiveSharedRule, written, source, target, a, b, c, d, e, p, x, xSquared, binomial, quartic,
    otherFactor, remainder, add, mul, neg, List.cons_append, List.nil_append] at hc ⊢
  read_rule at hc ⊢

  obtain ⟨he, hrem, hu₀, hu₂⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨S ^ q, Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := env "d" + env "e" * v ^ 2
  let V := env "b" * env "e" + -1 * (env "c" * env "d") + env "c" * env "e" * v ^ 2
  have hp : P.powDefined Q q := hv
  have eqQ : Q = S * (U * V) := split_eq he hrem v
  have hU₀ : 0 ≤ U := add_nonneg (hu₀.elim le_of_lt (fun h => le_of_eq h.symm))
    (mul_nonneg (hu₂.elim le_of_lt (fun h => le_of_eq h.symm)) (sq_nonneg v))
  have hU : 0 < U := lt_of_le_of_ne hU₀ (fun h => laws.pow.ne_zero _ _ hp (by rw [eqQ, ← h, zero_mul, mul_zero]))
  obtain ⟨hu, hdv, hpull⟩ := direct_factor_values E hS eqQ hp (Or.inl hU)
  have hN : P.pow U (q + 1) * P.pow V q ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu) (laws.alg.ne_zero _ _ hdv)
  refine ⟨⟨hu, hdv⟩, ⟨hv, ⟨hu, hdv⟩, hN⟩, ?_, ?_⟩
  · change (U * P.pow Q q) * (P.pow U (q + 1) * P.pow V q)⁻¹ = S ^ q
    rw [hpull, ← div_eq_mul_inv, mul_div_cancel_right₀ _ hN]
  · exact hpull.symm

theorem negativeComplementRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] negativeComplementRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let laws := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [negativeComplementRule, written, source, target, a, b, c, d, e, p, x, xSquared, binomial,
    quartic, reversedBinomial, reversedComplement, remainder, add, mul, neg, List.cons_append,
    List.nil_append] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨he, hrem, hv₀, hv₂⟩ := hc
  let S := (env "e" ^ 2)⁻¹
  have hS : 0 < S := inv_pos.mpr (sq_pos_of_ne_zero he)
  let q := env "p"
  refine ⟨-(S ^ q), Filter.Eventually.of_forall fun x hx => ?_⟩
  let Q := env "a" + env "b" * x ^ 2 + env "c" * x ^ 4
  let U := -1 * env "d" + -1 * env "e" * x ^ 2
  let V := -1 * (env "b" * env "e" + -1 * (env "c" * env "d")) + -1 * (env "c" * env "e") * x ^ 2
  have eqU : env "d" + env "e" * x ^ 2 = -U := by dsimp [U]; ring
  have eqQ : Q = S * (U * V) := (split_eq he hrem x).trans (by dsimp only [U, V]; ring)
  have hvInt : 0 ≤ -1 * (env "b" * env "e" + -1 * (env "c" * env "d")) := by
    rw [neg_one_mul, neg_nonneg]
    exact hv₀.elim le_of_lt (fun h => le_of_eq h.symm)
  have hvSlope : 0 ≤ -1 * (env "c" * env "e") := by
    rw [neg_one_mul, neg_nonneg]
    exact hv₂.elim le_of_lt (fun h => le_of_eq h.symm)
  have hp : P.powDefined Q q := hx
  have hV : 0 < V := lt_of_le_of_ne (add_nonneg hvInt (mul_nonneg hvSlope (sq_nonneg x)))
    (fun hz => laws.pow.ne_zero _ _ hp (by rw [eqQ, ← hz, mul_zero, mul_zero]))
  obtain ⟨hu, hv, hvalue⟩ := direct_factor_values E hS eqQ hp (.inr hV)
  have hN := mul_ne_zero (laws.alg.ne_zero _ _ hu) (laws.alg.ne_zero _ _ hv)
  refine ⟨⟨hu, hv⟩, ⟨hx, ⟨hu, hv⟩, hN⟩, ?_, ?_⟩
  · change ((env "d" + env "e" * x ^ 2) * P.pow Q q) * (P.pow U (q + 1) * P.pow V q)⁻¹ = _
    rw [eqU, neg_mul, hvalue, ← div_eq_mul_inv, neg_div, mul_div_cancel_right₀ _ hN]
  · change _ = (env "d" + env "e" * x ^ 2) * P.pow Q q
    rw [eqU, neg_mul U, hvalue, neg_mul]

private theorem complex_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" complexRule.conditions source [binomial, otherFactor] := by
  let laws := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ _ B hB => ?_
  simp only [complexRule, written, remainder, a, b, c, d, e, add, mul, neg, List.cons_append, List.nil_append] at hc
  read_rule at hc
  have hD (z : ℂ) : HasNonzeroDerivativeNear z (fun x : ℂ => env "d" + env "e" * x ^ 2) :=
    variesNear_quadratic (A := env "d") (B := 0) (C := env "e") (.inr hc.1)
      (fun x => by ring) z
  have hL (z : ℂ) : HasNonzeroDerivativeNear z
      (fun x : ℂ => env "b" * env "e" + -1 * (env "c" * env "d") + env "c" * env "e" * x ^ 2) :=
    variesNear_quadratic (A := env "b" * env "e" + -1 * (env "c" * env "d")) (B := 0)
      (C := env "c" * env "e") (.inr (mul_ne_zero hc.2.2 hc.1)) (fun x => by ring) z
  rcases List.mem_cons.1 hB with rfl | hB
  · refine ⟨.of_forall fun y => ?_, ?_⟩
    · simp only [binomial, d, e, xSquared, x, add, mul]; read_rule
    · simp only [binomial, d, e, xSquared, x, add, mul]; read_rule; exact hD t
  · obtain rfl := List.mem_singleton.1 hB
    refine ⟨.of_forall fun y => ?_, ?_⟩
    · simp only [otherFactor, b, c, d, e, xSquared, x, add, mul, neg]; read_rule
    · simp only [otherFactor, b, c, d, e, xSquared, x, add, mul, neg]; read_rule; exact hL t

theorem complexRule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] complexRule .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning]) complex_cuts (.inl rfl) fun E => ?_
  let laws := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have onChart (v : ℂ) (h : TermIsDefined I P (Function.update env "x" v)
      (undefinedOnBranchCutsOf source [binomial, otherFactor])) :=
    termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E source binomial otherFactor _
      ((laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have ht := onChart t hF
  have hval (v : ℂ) : exprValue I P (Function.update env "x" v) (undefinedOnBranchCutsOf source [binomial, otherFactor]) =
      exprValue I P (Function.update env "x" v) source := by
    rw [← (laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      ← (laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [complexRule, written, source, target, a, b, c, d, e, p, x, xSquared, binomial, quartic, otherFactor, remainder, add, mul, neg,
    undefinedAtZerosOf, List.cons_append, List.nil_append] at hc ht onChart hval ⊢
  read_rule at hc ht onChart hval ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "p" = p at hc ht onChart hval ⊢
  let Q := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℂ => d + e * x ^ 2
  let V := fun x : ℂ => b * e + -1 * (c * d) + c * e * x ^ 2
  have hq := laws.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) ht.1
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (U x) p :=
    ((show ContinuousAt U t by dsimp [U]; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds ht.2.1)).mono fun _ h => .inl h
  have hv : ∀ᶠ x in 𝓝 t, P.powDefined (V x) p :=
    ((show ContinuousAt V t by dsimp [V]; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds ht.2.2)).mono fun _ h => .inl h
  have hQ := split_eq hc.1 hc.2.1
  have h := eventually_pow_div_mul_pow_eq laws (Q := Q) (U := U) (V := V) (p := p)
    (inv_ne_zero (pow_ne_zero _ hc.1)) (by
      filter_upwards [hq, hu, hv] with x hq hu hv
      exact ⟨hQ x, bin_deriv _ _ x, bin_deriv _ _ x, hq, hu, hv⟩) 1
  let M (x : ℂ) := P.pow (U x) p * P.pow (V x) p
  let N (x : ℂ) := P.pow (U x) (p + 1) * P.pow (V x) p
  let K := P.pow (Q t) p * (M t)⁻¹
  refine ⟨K, ?_⟩
  filter_upwards [h, hu, hv] with x hk hu hv hx
  have hu' := laws.powDefined_add_one_iff.2 hu
  have hN : N x ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu') (laws.alg.ne_zero _ _ hv)
  have hux := laws.pow.ne_zero _ _ hu
  have hnEq : N x = U x * M x := by
    dsimp [N, M]
    rw [laws.pow_add_one hux]
    ring
  have hRatio : U x * P.pow (Q x) p * (N x)⁻¹ = K := by
    have hk' : P.pow (Q x) p * (M x)⁻¹ = K := by simpa only [M, K, one_mul, P] using hk
    rw [hnEq, mul_inv_rev, ← hk']
    field_simp [hux]
  refine ⟨⟨hu', hv⟩, ⟨(onChart x hx).1, ⟨hu', hv⟩, hN⟩, hRatio, ?_⟩
  rw [hval]
  change K * N x = U x * P.pow (Q x) p
  rw [← hRatio]
  exact cancel hN _

private theorem biquadratic_complex_cuts (E : HeadInterpretation ℂ) :
    BranchCutsAreThin (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) "x" biquadraticFactorComplex.conditions evenSource [binomial, evenComplement] := by
  let laws := InterpretationLaws.complexWithHeads E
  refine branchCutsAreThin_of_varying_bases fun env hc t _ hF B hB => ?_
  simp only [biquadraticFactorComplex, written, evenRemainder, a, c, d, e, add, mul, neg, List.cons_append, List.nil_append] at hc
  read_rule at hc
  have hc₀ : env "c" ≠ 0 := by
    intro hz
    have hrem := hc.2
    rw [hz, zero_mul, zero_mul, add_zero, mul_eq_zero] at hrem
    have ha := hrem.resolve_right (pow_ne_zero _ hc.1)
    have hp := hF.self_of_nhds
    simp only [evenSource, evenQuartic, a, c, p, x, mul, add] at hp
    read_rule at hp
    exact laws.pow.ne_zero _ _ hp.2 (by rw [ha, hz, zero_mul, zero_add])
  have hD (z : ℂ) : HasNonzeroDerivativeNear z (fun x : ℂ => env "d" + env "e" * x ^ 2) :=
    variesNear_quadratic (A := env "d") (B := 0) (C := env "e") (.inr hc.1)
      (fun x => by ring) z
  have hL (z : ℂ) : HasNonzeroDerivativeNear z
      (fun x : ℂ => -1 * (env "c" * env "d") + env "c" * env "e" * x ^ 2) :=
    variesNear_quadratic (A := -1 * (env "c" * env "d")) (B := 0)
      (C := env "c" * env "e") (.inr (mul_ne_zero hc₀ hc.1)) (fun x => by ring) z
  rcases List.mem_cons.1 hB with rfl | hB
  · refine ⟨.of_forall fun y => ?_, ?_⟩
    · simp only [binomial, d, e, xSquared, x, add, mul]; read_rule
    · simp only [binomial, d, e, xSquared, x, add, mul]; read_rule; exact hD t
  · obtain rfl := List.mem_singleton.1 hB
    refine ⟨.of_forall fun y => ?_, ?_⟩
    · simp only [evenComplement, evenIntercept, c, d, e, xSquared, x, add, mul, neg]; read_rule
    · simp only [evenComplement, evenIntercept, c, d, e, xSquared, x, add, mul, neg]; read_rule; exact hL t

theorem biquadraticFactorComplex_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] biquadraticFactorComplex .complex := by
  apply holdsForAllExponentsWithHeads_of_holdsOffAllCutsWithHeads (by decide)
  refine holdsOffAllCutsWithHeads_reduction_off_branch_cuts ⟨rfl, rfl, rfl, rfl⟩
    (by simp [AllHeadsHaveMeaning]) biquadratic_complex_cuts (.inl rfl) fun E => ?_
  let laws := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  refine laws.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t hF => ?_
  let I := FieldInterpretation.complex.withHeadInterpretation E
  have onChart (v : ℂ) (h : TermIsDefined I P (Function.update env "x" v)
      (undefinedOnBranchCutsOf evenSource [binomial, evenComplement])) :=
    termIsDefined_and_mem_slitPlane_of_undefinedOnBranchCutsOf_pair E evenSource binomial evenComplement _
      ((laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 h)
  have ht := onChart t hF
  have hval (v : ℂ) : exprValue I P (Function.update env "x" v) (undefinedOnBranchCutsOf evenSource [binomial, evenComplement]) =
      exprValue I P (Function.update env "x" v) evenSource := by
    rw [← (laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).1,
      ← (laws.evalWithPowers_eq_exprValue_and_defined_iff _ _).1, evalWithPowers_undefinedOnBranchCutsOf]
  simp only [biquadraticFactorComplex, written, evenSource, target, a, c, d, e, p, x, xSquared, binomial, evenQuartic, evenComplement, evenIntercept, evenRemainder, add, mul, neg,
    undefinedAtZerosOf, List.cons_append, List.nil_append] at hc ht onChart hval ⊢
  read_rule at hc ht onChart hval ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "p" = p at hc ht onChart hval ⊢
  let Q := fun x : ℂ => a + c * x ^ 4
  let U := fun x : ℂ => d + e * x ^ 2
  let V := fun x : ℂ => -1 * (c * d) + c * e * x ^ 2
  have hq := laws.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) ht.1
  have hu : ∀ᶠ x in 𝓝 t, P.powDefined (U x) p :=
    ((show ContinuousAt U t by dsimp [U]; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds ht.2.1)).mono fun _ h => .inl h
  have hv : ∀ᶠ x in 𝓝 t, P.powDefined (V x) p :=
    ((show ContinuousAt V t by dsimp [V]; fun_prop).eventually
      (Complex.isOpen_slitPlane.mem_nhds ht.2.2)).mono fun _ h => .inl h
  have hQ (v : ℂ) : Q v = (e^2)⁻¹ * (U v * V v) := by
    simpa only [Q, U, V, zero_mul, neg_zero, add_zero, zero_add] using
      split_eq (b := 0) hc.1 (by simpa using hc.2) v
  have h := eventually_pow_div_mul_pow_eq laws (Q := Q) (U := U) (V := V) (p := p)
    (inv_ne_zero (pow_ne_zero _ hc.1)) (by
      filter_upwards [hq, hu, hv] with x hq hu hv
      exact ⟨hQ x, bin_deriv _ _ x, bin_deriv _ _ x, hq, hu, hv⟩) 1
  let M (x : ℂ) := P.pow (U x) p * P.pow (V x) p
  let N (x : ℂ) := P.pow (U x) (p + 1) * P.pow (V x) p
  let K := P.pow (Q t) p * (M t)⁻¹
  refine ⟨K, ?_⟩
  filter_upwards [h, hu, hv] with x hk hu hv hx
  have hu' := laws.powDefined_add_one_iff.2 hu
  have hN : N x ≠ 0 := mul_ne_zero (laws.alg.ne_zero _ _ hu') (laws.alg.ne_zero _ _ hv)
  have hux := laws.pow.ne_zero _ _ hu
  have hnEq : N x = U x * M x := by
    dsimp [N, M]
    rw [laws.pow_add_one hux]
    ring
  have hRatio : U x * P.pow (Q x) p * (N x)⁻¹ = K := by
    have hk' : P.pow (Q x) p * (M x)⁻¹ = K := by simpa only [M, K, one_mul, P] using hk
    rw [hnEq, mul_inv_rev, ← hk']
    field_simp [hux]
  refine ⟨⟨hu', hv⟩, ⟨(onChart x hx).1, ⟨hu', hv⟩, hN⟩, hRatio, ?_⟩
  rw [hval]
  change K * N x = U x * P.pow (Q x) p
  rw [← hRatio]
  exact cancel hN _

/-- At any regular principal source point, rescaling both residual
binomials by their center values gives a two-binomial handoff without
auxiliary cuts on that germ. This does not change the written matcher. -/
theorem complex_recentered_shared_factor (E : HeadInterpretation ℂ) {a b c d e p t : ℂ}
    (he : e ≠ 0) (hr : a * e ^ 2 + -1 * (b * d * e) + c * d * d = 0)
    (hq : (PowerExtension.complexWithHeads E).powDefined (a + b * t ^ 2 + c * t ^ 4) p) :
    let Q (x : ℂ) := a + b * x ^ 2 + c * x ^ 4
    let D (x : ℂ) := d + e * x ^ 2
    let W (x : ℂ) := b * e + -1 * (c * d) + c * e * x ^ 2
    let U (x : ℂ) := D x / D t
    let V (x : ℂ) := W x / W t
    U t = 1 ∧ V t = 1 ∧ ∀ᶠ x in 𝓝 t,
      U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane ∧
      (D t * Q t ^ p) * (U x ^ (p + 1) * V x ^ p) = D x * Q x ^ p := by
  intro Q D W U V
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  have hQ₀ : ∀ x, Q x = (e ^ 2)⁻¹ * (D x * W x) := split_eq he hr
  have hn : D t ≠ 0 ∧ W t ≠ 0 := by
    have ht : Q t ≠ 0 := L.pow.ne_zero _ _ hq
    rw [hQ₀] at ht
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul ht)
  have hu : U t = 1 := div_self hn.1
  have hv : V t = 1 := div_self hn.2
  let K := (e ^ 2)⁻¹ * D t * W t
  have hK (x : ℂ) : Q x = K * (U x * V x) := by
    rw [hQ₀]
    dsimp only [K, U, V]
    field_simp [hn.1, hn.2]
  have hU (x : ℂ) : HasStrictDerivAt U (e * (2 * x) / D t) x := (bin_deriv _ _ x).div_const _
  have hV (x : ℂ) : HasStrictDerivAt V (c * e * (2 * x) / W t) x := (bin_deriv _ _ x).div_const _
  have hUs := (hU t).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (hu ▸ Complex.one_mem_slitPlane))
  have hVs := (hV t).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (hv ▸ Complex.one_mem_slitPlane))
  have hP := L.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) hq
  have hM := eventually_pow_div_mul_pow_eq L (Q := Q) (U := U) (V := V) (p := p)
    (K := K) (mul_ne_zero (mul_ne_zero (inv_ne_zero (pow_ne_zero _ he)) hn.1) hn.2) (by
      filter_upwards [hUs, hVs, hP] with x hx hy hz
      exact ⟨hK x, hU x, hV x, hz, .inl hx, .inl hy⟩) 1
  refine ⟨hu, hv, ?_⟩
  filter_upwards [hUs, hVs, hM] with x hx hy hz
  have hOne : (PowerExtension.complexWithHeads E).pow 1 p = 1 := Complex.one_cpow _
  simp only [hu, hv, hOne, one_mul, inv_one] at hz
  have hMul := congrArg (fun w => w * (P.pow (U x) p * P.pow (V x) p)) hz
  have hN := mul_ne_zero (L.alg.ne_zero _ _ (show P.powDefined (U x) p from .inl hx))
    (L.alg.ne_zero _ _ (show P.powDefined (V x) p from .inl hy))
  rw [cancel hN] at hMul
  refine ⟨hx, hy, ?_⟩
  change (D t * P.pow (Q t) p) * (P.pow (U x) (p + 1) * P.pow (V x) p) = D x * P.pow (Q x) p
  rw [L.pow_add_one (Complex.slitPlane_ne_zero hx), hMul]
  dsimp only [U]
  field_simp [hn.1]
  change P.pow (Q t) p * D x * P.pow (U x) p * P.pow (V x) p =
    D x * P.pow (V x) p * P.pow (Q t) p * P.pow (U x) p
  ring


end OSR.RubiExtension.Trinomials.SharedFactor

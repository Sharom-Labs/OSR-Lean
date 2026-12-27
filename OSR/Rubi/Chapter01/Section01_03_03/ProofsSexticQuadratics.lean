module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_03.StatedSexticPower
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.String
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_03_03.ProofsSexticPower
import OSR.Toolkit.LinearCombinationPolynomials

@[expose] public section
noncomputable section

/-! # Splitting a constrained sextic into three quadratics -/

namespace OSR.Rubi

open OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology
open Lean.Parser.Tactic

local notation "𝕀" E => FieldInterpretation.complex.withHeadInterpretation E
local notation "𝕡" E => PowerExtension.complexWithHeads E
local notation "original" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting
local notation "factorsRule" => rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors

/-- Introducing `k³ = a² d` imposes no restriction on `a` or `d`, including `d = 0`. -/
theorem exists_sextic_linear_coefficient (a d : ℂ) : ∃ k : ℂ, k ^ 3 = a ^ 2 * d := by
  refine ⟨(a ^ 2 * d) ^ ((3 : ℂ)⁻¹), ?_⟩
  rw [← Complex.cpow_nat_mul]
  norm_num

private def omega3 : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 3)

private theorem omega3_cube : omega3 ^ 3 = 1 := by
  rw [omega3, ← Complex.exp_nat_mul]
  convert Complex.exp_two_pi_mul_I using 2
  push_cast
  ring

private theorem omega3_sum : omega3 ^ 2 + omega3 + 1 = 0 := by
  have n : omega3 ≠ 1 := by
    intro h
    have hd := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (k := 1) (N := 3) (by decide)).1 (by simpa [omega3] using h)
    exact (by decide : ¬ 3 ∣ (1 : ℕ)) hd
  apply (mul_eq_zero.1 (show (omega3 - 1) * (omega3 ^ 2 + omega3 + 1) = 0 by
    linear_combination omega3_cube)).resolve_left (sub_ne_zero.2 n)

private theorem sextic_three_factors (q : ℂ[X]) (x k : ℂ)
    (hd : q.natDegree = 6) (h1 : q.coeff 1 = 0) (h5 : q.coeff 5 = 0)
    (h2 : q.coeff 2 ^ 2 = 3 * q.coeff 0 * q.coeff 4)
    (h3 : q.coeff 2 ^ 3 = 27 * q.coeff 0 ^ 2 * q.coeff 6)
    (hk : k ^ 3 = q.coeff 0 ^ 2 * q.coeff 3) :
    let u := q.coeff 0 + q.coeff 2 * x ^ 2 / 3
    (u + k * x) * (u + omega3 * k * x) * (u + omega3 ^ 2 * k * x) = q.coeff 0 ^ 2 * q.eval x := by
  let u := q.coeff 0 + q.coeff 2 * x ^ 2 / 3
  have hsplit (u y : ℂ) : (u + y) * (u + omega3 * y) * (u + omega3 ^ 2 * y) = u ^ 3 + y ^ 3 := by
    linear_combination (u ^ 2 * y + u * y ^ 2) * omega3_sum + (u * y ^ 2 + y ^ 3) * omega3_cube
  change (u + k * x) * (u + omega3 * k * x) * (u + omega3 ^ 2 * k * x) = _
  simp only [mul_assoc, hsplit, mul_pow, hk]
  rw [eval_eq_sum_range' (n := 7) (by omega)]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
    h1, h5, zero_mul, add_zero, u]
  field_simp
  linear_combination 9 * q.coeff 0 * x ^ 4 * h2 + x ^ 6 * h3

local macro "read_factors" loc:(location)? : tactic =>
  `(tactic| simp only [DefinedWithPowers, evalWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
    ConditionHoldsWithPowers, Expr.args, Expr.closed, Bool.false_eq_true, Bool.true_eq, Bool.and_false,
    Bool.false_and, false_and, false_or, true_and, and_true, Int.cast_ofNat, Int.cast_zero, Int.cast_one,
    Int.cast_neg, sextic_pow_three, sextic_pow_two, Function.update_apply, String.reduceEq, ite_true, ite_false,
    dite_true, dite_false] $[$loc]?)

private theorem sextic_omega (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (hi : E.head ⟨"nums1", "i"⟩ [] = Complex.I) (hd : E.headDefined ⟨"nums1", "i"⟩ []) :
    DefinedWithPowers (𝕀 E) (𝕡 E) ρ sexticOmega ∧ evalWithPowers (𝕀 E) (𝕡 E) ρ sexticOmega = omega3 := by
  simp only [sexticOmega]
  read_factors
  have ext : (𝕀 E).ext = E := rfl
  simp [ext, hi, hd, omega3, FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex]

private theorem sextic_linear_coefficient_read (E : HeadInterpretation ℂ) (ρ : String → ℂ)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticFn E "Q6")) :
    ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ sexticLinearCoefficientCondition ↔
      ρ "k" ^ 3 = (sexticPolynomial E).coeff 0 ^ 2 * (sexticPolynomial E).coeff 3 := by
  have c0 : DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 0) ∧ _ := sextic_coeff E hC hf 0 ρ
  have c3 : DefinedWithPowers (𝕀 E) (𝕡 E) ρ (sexticCoeff 3) ∧ _ := sextic_coeff E hC hf 3 ρ
  change _ ∧ evalWithPowers _ _ _ (sexticCoeff 0) = _ at c0
  change _ ∧ evalWithPowers _ _ _ (sexticCoeff 3) = _ at c3
  simp only [sexticLinearCoefficientCondition]
  read_factors
  constructor
  · intro h
    simpa only [c0.2, c3.2] using h.2.2
  · intro h
    refine ⟨.inl ⟨3, by simp, by omega⟩, ⟨⟨c0.1, .inl ⟨2, by simp, by omega⟩⟩, c3.1⟩, ?_⟩
    rwa [c0.2, c3.2]

private theorem sextic_quadratic_read (E : HeadInterpretation ℂ) (ρ : String → ℂ) (x w : ℂ) (e : Expr)
    (hC : E.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (sexticFn E "Q6"))
    (hw : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) e)
    (hv : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) e = w) :
    DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic e) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic e) =
        (sexticPolynomial E).coeff 0 + (sexticPolynomial E).coeff 2 * x ^ 2 / 3 + w * ρ "k" * x := by
  have c0 : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 0) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 0) = _ := sextic_coeff E hC hf 0 _
  have c2 : DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 2) ∧
      evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticCoeff 2) = _ := sextic_coeff E hC hf 2 _
  simp only [sexticQuadratic]
  read_factors
  exact ⟨⟨⟨c0.1, ⟨c2.1, .inl ⟨2, by simp, by omega⟩⟩, by norm_num⟩, hw⟩, by rw [c0.2, c2.2, hv]⟩


private theorem sextic_factor_power_identity (E : HeadInterpretation ℂ) {a u v w q p : ℂ} {j : ℤ}
    (ha : a ≠ 0) (hp : p = j) (h : u * v * w = a ^ 2 * q) :
    (𝕡 E).pow a (-2 * p) * ((𝕡 E).pow u p * (𝕡 E).pow v p * (𝕡 E).pow w p) = (𝕡 E).pow q p := by
  let K := PowerDerivativeLaws.complexWithHeads E
  rw [hp, ← show ((-2 * j : ℤ) : ℂ) = -2 * j by push_cast; ring]
  simp only [K.pow_int]
  rw [← mul_zpow, ← mul_zpow, h, mul_zpow, ← zpow_natCast, ← zpow_mul, ← mul_assoc, ← zpow_add₀ ha]
  simp

/-- Over ℂ the original nonzero domain suffices for all three powered factors. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors.heads factorsRule .complex := .of_off_all_cuts (by decide) <| by
  change AllHeadsHaveMeaning HeadSemantics.complex rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads ∧ _
  let hs := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads,
    isPolynomial, polynomialCoefficient, polynomialDegree, imaginaryUnit], ?_⟩
  intro E hE
  have hE' : E.Admits HeadSemantics.complex hs := hE
  have hP := hE' isPolynomial (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hC := hE' polynomialCoefficient (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hX := hE' polynomialDegree (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hi := hE' imaginaryUnit (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl []
  let K := PowerDerivativeLaws.complexWithHeads E
  change ReductionHoldsForAllExponents (𝕀 E) (𝕡 E) "x" (factorsRule).conditions (factorsRule).body
    (factorsRule).result (factorsRule).integrals
  intro ρ hc t hF
  have hOrig (c) (hc' : c ∈ (original).conditions) := hc c (List.mem_append_left _ hc')
  obtain ⟨j, hj⟩ := (hOrig (.int (.var "p")) (List.mem_cons_self ..)).2
  have hp : ρ "p" = j := (𝕀 E).toInt?_eq _ _ |>.1 hj
  let q := sexticPolynomial E
  let a := q.coeff 0
  let b := q.coeff 2
  obtain ⟨hf, hn, h1, h5, h2, h3⟩ := sextic_guards E ρ hP hC hX hOrig
  have hc0 (s : String → ℂ) : DefinedWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0) ∧
      evalWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0) = a := sextic_coeff E hC hf 0 s
  have ha : a ≠ 0 := by
    have h := hc (.ne (sexticCoeff 0) (.int 0)) (List.mem_append_right _ (by simp))
    simpa only [ConditionHoldsWithPowers, (hc0 ρ).2, evalWithPowers, Int.cast_zero] using h.2.2
  have hk := (sextic_linear_coefficient_read E ρ hC hf).1
    (hc sexticLinearCoefficientCondition (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  let u := fun x : ℂ => a + b * x ^ 2 / 3
  let f := fun (w x : ℂ) => u x + w * ρ "k" * x
  have fact (x : ℂ) : f 1 x * f omega3 x * f (omega3 ^ 2) x = a ^ 2 * E.fn "Q6" [x] := by
    have h := sextic_three_factors q x (ρ "k") hn h1 h5 h2 h3 hk
    have eq := polynomialOfFunction_eval hf x
    change q.eval x = E.fn "Q6" [x] at eq
    simpa [f, u, a, b, eq] using h
  let i := (factorsRule).integrals.head (by simp [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors])
  have packed (x : ℂ) := sextic_omega E (Function.update ρ "x" x) hi.1 (hi.2.2 rfl)
  have read (x : ℂ) :
      (DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.int 1)) ∧
        evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.int 1)) = f 1 x) ∧
      (DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic sexticOmega) ∧
        evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic sexticOmega) = f omega3 x) ∧
      (DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.pow sexticOmega (.int 2))) ∧
        evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (sexticQuadratic (.pow sexticOmega (.int 2))) = f (omega3 ^ 2) x) := by
    refine ⟨sextic_quadratic_read E ρ x 1 _ hC hf trivial (by simp [evalWithPowers]),
      sextic_quadratic_read E ρ x omega3 _ hC hf (packed x).1 (packed x).2,
      sextic_quadratic_read E ρ x (omega3 ^ 2) _ hC hf (sextic_positive_literal E _ _ 2 (packed x).1) ?_⟩
    simp [evalWithPowers, sextic_pow_two, (packed x).2]
  have evalI (x : ℂ) : evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) i.2 =
      E.fn "P" [x] * (E.fn "Q" [x])⁻¹ *
        ((𝕡 E).pow (f 1 x) (ρ "p") * (𝕡 E).pow (f omega3 x) (ρ "p") * (𝕡 E).pow (f (omega3 ^ 2) x) (ρ "p")) := by
    simp only [i, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors, List.head_cons]
    read_factors
    simp only [K.pow_neg_one, (read x).1.2, (read x).2.1.2, (read x).2.2.2]
    rfl
  refine ⟨?_, fun Φ hΦ => ⟨?_, ?_⟩⟩
  · intro h hi
    have eq : h = i := List.mem_singleton.1 hi
    subst h
    refine hF.mono fun x hx => ?_
    have hQ : (𝕡 E).powDefined (E.fn "Q6" [x]) (ρ "p") := hx.2.2.2.resolve_left (by simp)
    have hN := K.ne_zero _ _ hQ
    have hprod : f 1 x * f omega3 x * f (omega3 ^ 2) x ≠ 0 := by
      rw [fact x]; exact mul_ne_zero (pow_ne_zero 2 ha) hN
    have hA := (mul_ne_zero_iff.mp hprod).1
    have hD (y : ℂ) (hy : y ≠ 0) : (𝕡 E).powDefined y (ρ "p") := by rw [hp]; exact K.int_defined y j hy
    change _ ∧ _
    refine ⟨hx.1, ?_⟩
    simp only [i, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors, List.head_cons]
    read_factors
    exact ⟨⟨⟨(read x).1.1, (by rw [(read x).1.2]; exact hD _ (mul_ne_zero_iff.mp hA).1)⟩,
      (read x).2.1.1, (by rw [(read x).2.1.2]; exact hD _ (mul_ne_zero_iff.mp hA).2)⟩,
      (read x).2.2.1, (by rw [(read x).2.2.2]; exact hD _ (mul_ne_zero_iff.mp hprod).2)⟩
  · refine .of_forall fun x => ?_
    let s := assignmentWithIntegralValues ρ ["I1"] Φ "x" x
    have ep : s "p" = ρ "p" := by simp [s, assignmentWithIntegralValues]
    have hex : evalWithPowers (𝕀 E) (𝕡 E) s (.app2 .mul (.int (-2)) (.var "p")) = ((-2 * j : ℤ) : ℂ) := by
      simp [evalWithPowers, ep, hp]
    refine ⟨⟨(hc0 s).1, ⟨trivial, trivial⟩, .inr ?_⟩, trivial⟩
    change (𝕡 E).powDefined (evalWithPowers (𝕀 E) (𝕡 E) s (sexticCoeff 0))
      (evalWithPowers (𝕀 E) (𝕡 E) s (.app2 .mul (.int (-2)) (.var "p")))
    rw [(hc0 s).2, hex]
    exact K.int_defined a _ ha
  · have H := (hΦ i (by exact List.mem_cons_self ..)).const_mul ((𝕡 E).pow a (-2 * ρ "p"))
    rw [evalI t] at H
    have hd : (𝕡 E).pow a (-2 * ρ "p") *
        (E.fn "P" [t] * (E.fn "Q" [t])⁻¹ *
          ((𝕡 E).pow (f 1 t) (ρ "p") * (𝕡 E).pow (f omega3 t) (ρ "p") * (𝕡 E).pow (f (omega3 ^ 2) t) (ρ "p"))) =
        evalWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" t) (original).body := by
      have hid := congrArg (fun z => E.fn "P" [t] * (E.fn "Q" [t])⁻¹ * z)
        (sextic_factor_power_identity E ha hp (fact t))
      simp only [rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting]
      read_factors
      have ext : (𝕀 E).ext = E := rfl
      simpa only [K.pow_neg_one, ext, mul_left_comm, mul_comm, mul_assoc] using hid
    rw [hd] at H
    convert H using 1 <;> try rfl
    funext x
    let s := assignmentWithIntegralValues ρ ["I1"] Φ "x" x
    change evalWithPowers (𝕀 E) (𝕡 E) s (Expr.app2 .mul
      (.pow (sexticCoeff 0) (.app2 .mul (.int (-2)) (.var "p"))) (.var "I1")) = _
    have ep : s "p" = ρ "p" := by simp [s, assignmentWithIntegralValues]
    have ei : s "I1" = Φ "I1" x := by simp [s, assignmentWithIntegralValues]
    read_factors
    rw [(hc0 s).2, ep, ei]
    rfl

/-- `Q6 = (1 + x²)³ + x³`, `P = Q = 1`, `p = -1`, and `k = 1` give an
admissible instance with three distinct quadratic factors. -/
theorem rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors_applies_complex :
    ∃ E : HeadInterpretation ℂ,
      E.Admits HeadSemantics.complex rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewritingQuadraticFactors.heads ∧
      ∃ ρ : String → ℂ,
        (∀ c ∈ (factorsRule).conditions, ConditionHoldsWithPowers (𝕀 E) (𝕡 E) ρ c) ∧
        ∀ᶠ x : ℂ in 𝓝 1, DefinedWithPowers (𝕀 E) (𝕡 E) (Function.update ρ "x" x) (factorsRule).body := by
  let hs := rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning HeadSemantics.complex hs
    (by simp [hs, AllHeadsHaveMeaning, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads,
      isPolynomial, polynomialCoefficient, polynomialDegree, imaginaryUnit])
  have hP := hE isPolynomial (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [hs, rubi01_03_03Rule019PolynomialTimesPolynomialPowerOverPolynomialRewriting.heads]) _ rfl
  let S := sexticSampleHeads E false
  let ρ := sexticSampleEnv
  refine ⟨S, sextic_sample_admits E false hs hE, ρ, ?_, sextic_sample_body E false⟩
  intro c hc
  rcases List.mem_append.1 hc with hc | hc
  · exact sextic_sample_guards false hP hC hX c hc
  · have hf : IsPolynomialFunction (sexticFn S "Q6") :=
      ⟨sexticSamplePoly false, fun _ => ⟨trivial, by simp [S, sexticFn, sexticSampleHeads]⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · have c0 : DefinedWithPowers (𝕀 S) (𝕡 S) ρ (sexticCoeff 0) ∧
          evalWithPowers (𝕀 S) (𝕡 S) ρ (sexticCoeff 0) = _ := sextic_coeff S hC hf 0 ρ
      refine ⟨c0.1, trivial, ?_⟩
      rw [c0.2, sextic_sample_q E false]
      norm_num [sexticSamplePoly, coeff_monomial, coeff_one, evalWithPowers]
    · rw [sextic_linear_coefficient_read S ρ hC hf, sextic_sample_q E false]
      norm_num [ρ, sexticSampleEnv, sexticSamplePoly, coeff_monomial, coeff_one]

end OSR.Rubi

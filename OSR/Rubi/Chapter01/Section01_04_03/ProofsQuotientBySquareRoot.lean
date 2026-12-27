module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRules001To063
public import OSR.Rubi.Chapter01.Section01_04_03.StatedRule010
public import OSR.Toolkit.LinearCombination
public import OSR.Toolkit.SquareRootCalc
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.EvenPolynomials
import OSR.Toolkit.ExponentialRules
import OSR.Toolkit.FlatSubstitution
import OSR.Toolkit.LocalSubstitution
import OSR.Toolkit.QuotientBySquareRootAlgebra
import OSR.Toolkit.SquareRootSubstitution

@[expose] public section

/-!
# Rubi section 1.4.3: substitution of a quotient by a square root

Rules with `y = N/√D`.
-/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

theorem rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.conditions rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.body rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.result rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.integrals rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.substs := by
  refine L.substitution_holds_with_locally_constant_factor (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "d" = d, env "p" = p at hc hF ⊢
  obtain ⟨⟨-, rfl⟩, a0, n0, d0⟩ := hc
  refine ⟨1 * a⁻¹, fun v => a * d * P.pow (a + b * P.pow v n) (2 * n⁻¹) * (a + b * P.pow v n)⁻¹ *
    (I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 ^ 3)⁻¹, ?_⟩
  filter_upwards [hF] with v ⟨⟨h1, ⟨_, h2⟩, r⟩, h0⟩
  have r0 := right_ne_zero_of_mul h0
  have U0 := left_ne_zero_of_mul h0
  have v0 := L.pow.ne_zero _ _ h1
  have K0 := L.alg.ne_zero _ _ h2
  have hU : HasStrictDerivAt (fun w => a + b * P.pow w n) (b * (n * P.pow v n * 1 / v)) v :=
    ((hasStrictDerivAt_powerExtension_comp L.pow (hasStrictDerivAt_id v) h1).const_mul b).const_add a
  have hD : HasStrictDerivAt (fun w => c * w ^ 2 + d * P.pow (a + b * P.pow w n) (2 * n⁻¹))
      (c * (2 * v) + d * (2 * n⁻¹ * P.pow (a + b * P.pow v n) (2 * n⁻¹) * (b * (n * P.pow v n * 1 / v)) / (a + b * P.pow v n))) v :=
    ((((hasStrictDerivAt_id v).fun_pow 2).const_mul c).fun_add ((hasStrictDerivAt_powerExtension_comp L.pow hU h2).const_mul d)).congr_deriv (by simp)
  have sq := Q.sq _ r
  have hd := (L.hasStrictDerivAt_div_root Q (hasStrictDerivAt_id v) hD r r0).congr_deriv
    (g' := a * d * P.pow (a + b * P.pow v n) (2 * n⁻¹) * (a + b * P.pow v n)⁻¹ *
      (I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 ^ 3)⁻¹) (by
      simp only [id]
      generalize I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 = R at r0 ⊢
      generalize P.pow (a + b * P.pow v n) (2 * n⁻¹) = K
      generalize P.pow v n = V at U0 ⊢
      field_simp; ring)
  have e : 1 + -1 * c * (v * (I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2)⁻¹) ^ 2 =
      d * P.pow (a + b * P.pow v n) (2 * n⁻¹) * (I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 ^ 2)⁻¹ := by
    generalize I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 = R at sq r0 ⊢
    generalize P.pow (a + b * P.pow v n) (2 * n⁻¹) = K at sq ⊢
    field_simp
    linear_combination sq
  rw [e]
  refine ⟨⟨⟨⟨⟨h1, n0, .inr h2⟩, r⟩, r0⟩, hd, mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero a0 d0) K0) (inv_ne_zero U0))
    (inv_ne_zero (pow_ne_zero 3 r0))⟩, ⟨a0, rfl⟩, mul_ne_zero (mul_ne_zero d0 K0) (inv_ne_zero (pow_ne_zero 2 r0)), ?_⟩
  generalize I.root (c * v ^ 2 + d * P.pow (a + b * P.pow v n) (2 * n⁻¹)) 2 = R at r0 ⊢
  generalize P.pow (a + b * P.pow v n) (2 * n⁻¹) = K at K0 ⊢
  generalize a + b * P.pow v n = U at U0 ⊢
  field_simp

theorem rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_real : rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_of_laws InterpretationLaws.real (.real _)

theorem rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_complex : rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule028OneOverProductOfBinomialAndSqrtOfSumOfXPowerAndBinomialSubstitution_holds_of_laws InterpretationLaws.complex (.complex _)

theorem rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.conditions rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.body rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.result rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.integrals rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "e" = e, env "f" = f, env "c" = c, env "d" = d, env "a" = a, env "b" = b at hc hF ⊢
  obtain ⟨h1, h2, f0, c0, d0, a0⟩ := hc
  have cf0 := mul_ne_zero c0 f0
  have hN := hF.self_of_nhds
  obtain ⟨r, h0⟩ := hN
  have r0 := right_ne_zero_of_mul h0
  have x0 := left_ne_zero_of_mul h0
  have sq := Q.sq _ r
  have D0 : a + b * t ^ 3 ≠ 0 := sq ▸ pow_ne_zero 2 r0
  obtain ⟨H0, E⟩ := cubic_quotient f0 c0 d0 a0 h1 h2 D0 x0
  generalize (d * e + 2 * c * f) * (c * f)⁻¹ = k at H0 E ⊢
  have hD : HasStrictDerivAt (fun w => a + b * w ^ 3) (3 * b * t ^ 2) t :=
    ((((hasStrictDerivAt_id t).fun_pow 3).const_mul b).const_add a).congr_deriv (by simp; ring)
  have hN : HasStrictDerivAt (fun w => 1 + (1 + k) * d * w * c⁻¹) ((1 + k) * d * c⁻¹) t :=
    ((((hasStrictDerivAt_id t).const_mul ((1 + k) * d)).mul_const c⁻¹).const_add 1).congr_deriv (by simp)
  have hd := (L.hasStrictDerivAt_div_root Q hN hD r r0).hasDerivAt
  have e1 : 1 + (3 + 2 * k) * a * ((1 + (1 + k) * d * t * c⁻¹) * (I.root (a + b * t ^ 3) 2)⁻¹) ^ 2 =
      (a + b * t ^ 3 + (3 + 2 * k) * a * (1 + (1 + k) * d * t * c⁻¹) ^ 2) * (I.root (a + b * t ^ 3) 2 ^ 2)⁻¹ := by
    rw [mul_pow, inv_pow, sq]; generalize a + b * t ^ 3 = D at D0 ⊢; field_simp
  refine ⟨(1 + k) * e * d⁻¹, _, ?_, hd, ?_, ?_⟩
  · filter_upwards [hF] with v ⟨r, h0⟩
    exact ⟨⟨⟨cf0, c0⟩, r, right_ne_zero_of_mul h0⟩, ⟨cf0, d0⟩, rfl⟩
  · have hc : ContinuousAt (fun u => 1 + (3 + 2 * k) * a * u ^ 2) ((1 + (1 + k) * d * t * c⁻¹) * (I.root (a + b * t ^ 3) 2)⁻¹) := by fun_prop
    exact (hc.eventually_ne (by rw [e1]; exact mul_ne_zero H0 (inv_ne_zero (pow_ne_zero 2 r0)))).mono fun u hu => ⟨cf0, hu⟩
  · rw [e1]
    generalize a + b * t ^ 3 + (3 + 2 * k) * a * (1 + (1 + k) * d * t * c⁻¹) ^ 2 = H at H0 E ⊢
    generalize (1 + k) * d * c⁻¹ * (a + b * t ^ 3) - (1 + (1 + k) * d * t * c⁻¹) * (3 * b * t ^ 2) * 2⁻¹ = M at E ⊢
    generalize I.root (a + b * t ^ 3) 2 = R at r0 ⊢
    generalize (1 + k) * e * d⁻¹ = C at E ⊢
    generalize c + d * t = X at x0 E ⊢
    field_simp
    linear_combination -E

theorem rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_real : rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponents .real :=
  rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_of_laws InterpretationLaws.real (.real _)

theorem rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_complex : rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_04_03Rule040LinearOverProductOfLinearAndSqrtCubicBinomialSubstitution_holds_of_laws InterpretationLaws.complex (.complex _)

theorem rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) (Q : SquareRootLaws I)
    (hP : I.ext.GivesMeaning Heads.isPolynomial.sym Heads.isPolynomialMeaning) (hC : I.ext.GivesMeaning Heads.polynomialCoefficient.sym Heads.polynomialCoefficientMeaning) (hX : I.ext.GivesMeaning Heads.polynomialDegree.sym Heads.polynomialDegreeMeaning) :
    SubstitutionHoldsForAllExponents I P "x" rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.conditions rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.body rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.result rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.integrals rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.substs := by
  refine L.substitution_holds_allowing_zero_derivative (fun _ => True) (by decide) (fun ρ h => ⟨(L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 h, trivial⟩) (fun ρ => (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).1)
    fun env hc t hF => ?_
  simp only [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "A" = A, env "B" = B at hc hF ⊢
  have T2 : I.toInt? (2 : 𝕜) = some 2 := toInt?_ofNat I 2
  have T : ∀ v : 𝕜, ∃ n : ℤ, some 2 = some n ∧ (n < 0 → ¬v = 0) := fun v => ⟨2, rfl, by norm_num⟩
  have p2 : ∀ v : 𝕜, P.pow v 2 = v ^ (2 : ℤ) := fun v => by simpa using L.pow.pow_int v 2
  have vP : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hc.1.2
  have vN := natDegree_eq_of_exponent_head_eq hX (f := ⟨fun v => I.ext.fn "v" [v], fun v => I.ext.fnDefined "v" [v]⟩) 2 (hc.2.2.1.2.trans Nat.cast_ofNat.symm)
  have vD : ∀ w, I.ext.fnDefined "v" [w] := fun w => (vP.choose_spec w).1
  obtain ⟨⟨v0, v2, v4⟩, vE⟩ := eval_even_quartic hC (g := ⟨fun v => I.ext.fn "v" [v ^ (2 : ℤ)], fun v =>
    (∃ n : ℤ, some 2 = some n ∧ (n < 0 → ¬v = 0)) ∧ I.ext.fnDefined "v" [v ^ (2 : ℤ)]⟩) vP
    (fun x => ⟨by simp only [vD, T, and_self], by norm_cast⟩) (vN ▸ by norm_num)
  have uP : Heads.IsPolynomialFunction (⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩ : PartialFunction 𝕜) := (hP _ _).1 hc.2.1.2
  have uN := natDegree_eq_of_exponent_head_eq hX (f := ⟨fun v => I.ext.fn "u" [v], fun v => I.ext.fnDefined "u" [v]⟩) 2 (hc.2.2.2.1.2.trans Nat.cast_ofNat.symm)
  have uD : ∀ w, I.ext.fnDefined "u" [w] := fun w => (uP.choose_spec w).1
  obtain ⟨⟨u0, u2, u4⟩, uE⟩ := eval_even_quartic hC (g := ⟨fun v => I.ext.fn "u" [v ^ (2 : ℤ)], fun v =>
    (∃ n : ℤ, some 2 = some n ∧ (n < 0 → ¬v = 0)) ∧ I.ext.fnDefined "u" [v ^ (2 : ℤ)]⟩) uP
    (fun x => ⟨by simp only [uD, T, and_self], by norm_cast⟩) (uN ▸ by norm_num)
  simp only [Heads.polynomialCoefficient] at v0 v2 v4 vE u0 u2 u4 uE
  simp only [T2, T, p2, vD, uD, true_and, and_true, true_or, exists_const] at hF hc v0 v2 v4 vE u0 u2 u4 uE ⊢
  simp only [T2, v0, v2, v4, u0, u2, u4, true_and, and_true] at hF hc ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [0] = α at hF hc vE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [2] = β at hF hc vE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "v" [v ^ (2 : ℤ)]] [4] = γ at hF hc vE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "u" [v ^ (2 : ℤ)]] [0] = δ at hF hc uE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "u" [v ^ (2 : ℤ)]] [2] = ε at hF hc uE ⊢
  generalize I.ext.bind { cd := "rubi1", name := "Coeff" } [fun v ↦ I.ext.fn "u" [v ^ (2 : ℤ)]] [4] = φ at hF hc uE ⊢
  have hR : ∀ w, HasStrictDerivAt (fun x => I.ext.fn "v" [x ^ (2 : ℤ)]) (2 * β * w + 4 * γ * w ^ 3) w := fun w => by
    simp only [vE]
    exact ((((hasStrictDerivAt_id w).fun_pow 2).const_mul β).const_add α |>.fun_add (((hasStrictDerivAt_id w).fun_pow 4).const_mul γ)).congr_deriv
      (by simp; ring)
  obtain ⟨-, -, -, -, h1, h2, a0⟩ := hc
  obtain ⟨u0, r, r0⟩ := hF.self_of_nhds
  have sq := (Q.sq _ r).trans (vE t)
  have hd := L.hasStrictDerivAt_div_root Q (hasStrictDerivAt_id t) (hR t) r r0
  simp only [id] at hd
  have k2 : δ + -1 * (β * δ + -1 * α * ε) * (t * (I.root (I.ext.fn "v" [t ^ (2 : ℤ)]) 2)⁻¹) ^ 2 =
      α * I.ext.fn "u" [t ^ (2 : ℤ)] * (I.root (I.ext.fn "v" [t ^ (2 : ℤ)]) 2 ^ 2)⁻¹ := by
    rw [uE]
    generalize I.root (I.ext.fn "v" [t ^ (2 : ℤ)]) 2 = R at sq r0 ⊢
    field_simp
    linear_combination δ * sq + t ^ 4 * h2
  have k0 := mul_ne_zero (mul_ne_zero a0 u0) (inv_ne_zero (pow_ne_zero 2 r0))
  refine ⟨A, (α - γ * t ^ 4) * (I.root (I.ext.fn "v" [t ^ (2 : ℤ)]) 2 ^ 3)⁻¹, hF.mono fun v hv => ⟨hv.2, rfl⟩,
    (hd.congr_deriv (by rw [vE]; ring)).hasDerivAt, ?_, ?_⟩
  · have hc : Continuous fun u : 𝕜 => δ + -1 * (β * δ + -1 * α * ε) * u ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_ne (k2 ▸ k0)
  rw [k2]
  generalize I.root (I.ext.fn "v" [t ^ (2 : ℤ)]) 2 = R at r0 ⊢
  generalize I.ext.fn "u" [t ^ (2 : ℤ)] = U at u0 ⊢
  field_simp
  linear_combination t ^ 4 * h1

theorem rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution_holds_of_laws (InterpretationLaws.realWithHeads E) (.real E) (hE Heads.isPolynomial (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl)⟩

theorem rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads, Heads.isPolynomial, Heads.polynomialCoefficient, Heads.polynomialDegree], fun E hE =>
    rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution_holds_of_laws (InterpretationLaws.complexWithHeads E) (.complex E) (hE Heads.isPolynomial (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl) (hE Heads.polynomialCoefficient (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl) (hE Heads.polynomialDegree (by simp [rubi01_04_03Rule010QuarticBinomialOverProductOfPolynomialInXSquaredAndSqrtOfPolynomialInXSquaredSubstitution.heads]) _ rfl)⟩

end OSR.Rubi

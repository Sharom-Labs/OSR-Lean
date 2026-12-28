module
public import OSR.Rubi.Chapter01.Section01_02_01_04Version4_16.ProofsVersion4_16Rules004To019OfQuadraticBinomialPowerAndTwoLinearPowersByRewriting
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.Algebraic

@[expose] public section
noncomputable section

/-! # Affine and quadratic-binomial powers at the written divisors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜]
variable {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- Split the quadratic while keeping the two coefficient inverses and the power chart. -/
def rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors : CalculusRule := { rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:4"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

/-- The same power chart for the nondegenerate statement. -/
def rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors : CalculusRule := { rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerate with
  id := "integration.rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:4"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .or (.int (.var "p")) (.gt (.var "a") (.int 0)),
    .or (.int (.var "p")) (.gt (.var "d") (.int 0)),
    .ne (.var "d") (.int 0),
    .ne (.var "e") (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k)
    (product : ∀ e1 e2 f1 f2 y r : 𝕜, ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e1) →
      ((∃ k, I.toInt? r = some k) ∨ I.lt 0 e2) → e2 * f1 + e1 * f2 = 0 →
      P.powDefined (e1 + f1 * y) r → P.powDefined (e2 + f2 * y) r →
      P.powDefined ((e1 + f1 * y) * (e2 + f2 * y)) r ∧
        P.pow ((e1 + f1 * y) * (e2 + f2 * y)) r = P.pow (e1 + f1 * y) r * P.pow (e2 + f2 * y) r)
    (factors : ∀ a c z p : 𝕜, I.lt 0 a → I.lt 0 c →
      P.powDefined (z * (a * (c ^ 2)⁻¹ * (2 * c - z))) p → I.lt 0 (a * c⁻¹) ∧
        P.powDefined z p ∧ P.powDefined (a * (c ^ 2)⁻¹ * (2 * c - z)) p) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.conditions
      rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.body
      rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.result rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.integrals := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors, rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨hrel, h1, h2, hd, he⟩ := hcs
  obtain ⟨⟨hD, hM⟩, hA⟩ := hF
  have split (y : 𝕜) (h : P.powDefined ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p) :
      P.powDefined (d + e * y) p ∧ P.powDefined (a * d⁻¹ + c * e⁻¹ * y) p ∧
        P.pow ((d + e * y) * (a * d⁻¹ + c * e⁻¹ * y)) p =
          P.pow (d + e * y) p * P.pow (a * d⁻¹ + c * e⁻¹ * y) p := by
    by_cases hk : ∃ k, I.toInt? p = some k
    · obtain ⟨k, hk⟩ := hk
      obtain rfl := (I.toInt?_eq _ _).1 hk
      have h0 := K.ne_zero _ _ h
      refine ⟨K.int_defined _ k (left_ne_zero_of_mul h0),
        K.int_defined _ k (right_ne_zero_of_mul h0), ?_⟩
      simp only [K.pow_int, mul_zpow]
    · have ha := h1.resolve_left hk
      have hd1 := h2.resolve_left hk
      have hc : c = -(a * e ^ 2 * (d ^ 2)⁻¹) := by field_simp; linear_combination hrel
      have e1 : a * d⁻¹ + c * e⁻¹ * y = a * (d ^ 2)⁻¹ * (2 * d - (d + e * y)) := by
        rw [hc]; field_simp; ring
      have e2 : a * d⁻¹ + -(a * (d ^ 2)⁻¹) * (e * y) = a * d⁻¹ + c * e⁻¹ * y := by
        rw [hc]; field_simp
      rw [e1] at h
      obtain ⟨hq, d1, d2⟩ := factors a d (d + e * y) p ha hd1 h
      rw [← e1] at d2
      have h3 := (product d (a * d⁻¹) 1 (-(a * (d ^ 2)⁻¹)) (e * y) p (Or.inr hd1) (Or.inr hq)
        (by field_simp; ring) (by rwa [one_mul]) (by rwa [e2])).2
      rw [one_mul, e2] at h3
      exact ⟨d1, d2, h3⟩
  have eA (x : 𝕜) : a + c * x ^ 2 = (d + e * x) * (a * d⁻¹ + c * e⁻¹ * x) := by
    field_simp
    linear_combination -x * hrel
  have hs (x : 𝕜) (h₁ : P.powDefined (d + e * x) m) (h₂ : P.powDefined (d + e * x) p) := by
    simpa using combine _ m p 1 h₁ h₂
  have hA' := hA.mono fun x h => split x (eA x ▸ h)
  refine ⟨⟨⟨(hD.and hA').mono fun x h => (hs x h.1 h.2.1).1, hM⟩, ⟨Or.inl hd, Or.inl he⟩,
    hA'.mono fun x h => h.2.1⟩, fun Φ h1 => ?_⟩
  convert h1 using 1
  rw [(hs t hD.self_of_nhds hA'.self_of_nhds.1).2, eA t, hA'.self_of_nhds.2.2]
  ring

theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_real : rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real
    Toolkit.real_pow_add_mul_intCast Toolkit.real_mul_pow_of_opposite_linears Section01_02_01_04Version4_16.real_powDefined_factors_of_powDefined_mul

theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_off_all_cuts : rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsOffAllCuts .complex :=
  rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex
    Toolkit.complex_pow_add_mul_intCast Toolkit.complex_mul_pow_of_opposite_linears Section01_02_01_04Version4_16.complex_powDefined_factors_of_powDefined_mul

theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_complex : rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_off_all_cuts


theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors_holds_real : rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_real

theorem rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors_holds_complex : rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingNondegenerateAtWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_02_01_04Version4_16Rule004TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_complex

/-- Transfer an integer affine power through the quadratic balance. -/
def rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors : CalculusRule := { rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:8"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.conditions rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.body rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.result rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.integrals := by
  refine L.reductionHolds_of_linear_combination (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors, rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq,
    ne_eq, not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, ite_false,
    true_and, and_true, Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg,
    Int.reduceLT, forall_const, zpow_neg, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff] at hc hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n,
      env "a" = a, env "c" = c, env "p" = p at *
  obtain ⟨hbal, ⟨j, rfl⟩, hd⟩ := hc
  obtain ⟨⟨hB, hF⟩, hQ⟩ := hF
  let B := d + e * x
  let C := d + -1 * e * x
  let Q := a + c * x ^ 2
  have eq : Q = a * (d ^ 2)⁻¹ * B * C := by
    dsimp [Q, B, C]
    field_simp
    linear_combination x ^ 2 * hbal
  have hQ0 : Q ≠ 0 := L.pow.ne_zero _ _ hQ
  have hC : C ≠ 0 := right_ne_zero_of_mul (eq ▸ hQ0)
  have ha : a ≠ 0 := by
    intro ha
    apply hQ0
    simp [eq, ha]
  have hB0 : B ≠ 0 := L.pow.ne_zero _ _ hB
  have pB := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j hB0 rfl rfl
  have pC := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j hC rfl rfl
  have pA := L.pow_eq_of_zpow_eq (e := (j : 𝕜)) j ha rfl rfl
  have pD := L.pow_eq_of_zpow_eq (v := d) (e := 2 * (j : 𝕜)) (r := (d ^ j) ^ 2) (2 * j) hd
    (by push_cast; ring) (by rw [mul_comm (2 : ℤ) j, zpow_mul, zpow_ofNat])
  have pQ := L.shift (v := Q) (e := (j : 𝕜) + p) (r := P.pow Q p * Q ^ j) 1 j hQ rfl
    (by push_cast; ring) (by rw [zpow_one])
  refine ⟨⟨⟨hF, pQ.1⟩, pC.1, ?_⟩, ⟨pD.1, pA.1, ?_⟩, ?_⟩
  · rw [pC.2]
    exact zpow_ne_zero _ hC
  · rw [pA.2]
    exact zpow_ne_zero _ ha
  · have hp : (d ^ 2) ^ j = (d ^ j) ^ 2 := by
      calc
        (d ^ 2) ^ j = d ^ ((2 : ℤ) * j) := by rw [zpow_mul, zpow_ofNat]
        _ = (d ^ j) ^ 2 := by rw [mul_comm (2 : ℤ) j, zpow_mul, zpow_ofNat]
    rw [pB.2, pC.2, pA.2, pD.2, pQ.2, eq, mul_zpow, mul_zpow, mul_zpow, inv_zpow, hp]
    have := zpow_ne_zero j hd
    have := zpow_ne_zero j ha
    have := zpow_ne_zero j hC
    field_simp
    ring_nf
    congr 2
    calc
      a * B * C * d⁻¹ ^ 2 = Q := by rw [eq]; ring
      _ = _ := by dsimp [Q]; ring

theorem rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_real : rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .real := rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws InterpretationLaws.real

theorem rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_complex : rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <| rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_of_laws InterpretationLaws.complex


/-- Transfer an integer affine power through the quadratic balance. -/
def rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors : CalculusRule := { rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewriting with
  id := "integration.rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:9"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .int (.var "m"),
    .ne (.var "d") (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_real : rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_real

theorem rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_complex : rubi01_02_01_04Version4_16Rule009TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors.HoldsForAllExponents .complex :=
  rubi01_02_01_04Version4_16Rule008TwoLinearPowersTimesQuadraticBinomialPowerRewritingAtWrittenDivisors_holds_complex

/-- The derivative identity holds at every order where its printed coefficients exist. -/
def rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors : CalculusRule := { rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedForm with
  id := "integration.rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.4 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:15"
  conditions := [.eq (.app2 .add (.app2 .mul (.var "c") (.pow (.var "d") (.int 2))) (.app2 .mul (.var "a") (.pow (.var "e") (.int 2)))) (.int 0),
    .eq (.app2 .add (.var "m") (.var "p")) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "e") (.var "f")) (.app2 .mul (.var "d") (.var "g"))) (.int 0),
    .ne (.var "c") (.int 0),
    .ne (.app2 .add (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.var "n"))) (.app2 .mul (.int (-1)) (.int 1))) (.int 0)] }

theorem rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors.conditions
      rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors.body rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors.result := by
  intro env hcs t hF
  simp [rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors, rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers] at hcs hF ⊢
  generalize env "a" = a, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env "g" = g, env
    "m" = m, env "n" = n, env "p" = p at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨⟨hba, hbb⟩, hbc⟩ := hF
  obtain ⟨he1, he2, he3, hg1, hn2⟩ := hcs
  have hv2 : p = -m := by linear_combination he2
  subst hv2
  clear he2
  have hba0 := K.ne_zero _ _ hba.self_of_nhds
  have hbb0 := K.ne_zero _ _ hbb.self_of_nhds
  have hbc0 := K.ne_zero _ _ hbc.self_of_nhds
  have hd1 : ∀ᶠ x in 𝓝 t, P.powDefined (d + e * x) (m + (-1)) :=
    hba.mono fun x h => K.defined_of_eq_add_int (-1) h (by push_cast; ring)
  have hd2 : ∀ᶠ x in 𝓝 t, P.powDefined (a + c * x ^ 2) (-m + 1) :=
    hbc.mono fun x h => K.defined_of_eq_add_int (1) h (by push_cast; ring)
  refine ⟨by tauto, ?_⟩
  refine ((((((K.hasDerivAt_comp_div (f := fun v => d + e * v) hd1.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _)).const_mul _).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => f + g * v) hbb.self_of_nhds
    (((hasDerivAt_id' t).const_mul _).const_add _))).fun_mul
    (K.hasDerivAt_comp_div (f := fun v => a + c * v ^ 2) hd2.self_of_nhds
    ((((hasDerivAt_id' t).fun_pow 2).const_mul _).const_add _))).mul_const _).fun_neg).congr_deriv
    ?_
  have hp1 : P.pow (a + c * t ^ 2) (-m + 1) = P.pow (a + c * t ^ 2) (-m) * (a + c * t ^ 2) ^ 1 :=
    K.pow_eq_pow_mul_of_eq_add_nat hbc0 _ _ 1 (by push_cast; ring)
  have hp2 : P.pow (d + e * t) (m + (-1)) = P.pow (d + e * t) m / (d + e * t) ^ 1 := by
    rw [K.pow_eq_pow_mul_of_eq_add_nat hba0 m (m + (-1)) 1 (by push_cast; ring)]
    exact (mul_div_cancel_right₀ _ (pow_ne_zero _ hba0)).symm
  simp only [hp1, hp2]
  clear hba hbb hbc hd1 hd2 hp1 hp2
  generalize P.pow (a + c * t ^ 2) (-m + 1) = W1 at *
  generalize P.pow (d + e * t) (m + (-1)) = W2 at *
  generalize P.pow (a + c * t ^ 2) (-m) = W3 at *
  generalize P.pow (d + e * t) m = W4 at *
  generalize P.pow (f + g * t) n = W5 at *
  generalize hz1 : d + e * t = z1 at *
  generalize hz2 : f + g * t = z2 at *
  generalize hz3 : a + c * t ^ 2 = z3 at *
  generalize hw2 : m + -n + -1 = w2 at *
  field_simp
  subst hw2 hz1 hz2 hz3
  grind

theorem rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors_holds_real : rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors.HoldsForAllExponents .real :=
  rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real

theorem rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors_holds_complex : rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi01_02_01_04Version4_16Rule015TwoLinearPowersTimesQuadraticBinomialPowerClosedFormAtWrittenDivisors_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex


end OSR.Rubi

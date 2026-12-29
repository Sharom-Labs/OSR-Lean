module

public import OSR.Rubi.Chapter01.Section01_02_03_01.ProofsRules001To010AndVersion4_16Rules001To008
public import OSR.Rubi.Chapter01.Section01_02_03_01.StatedRule002
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.Algebraic
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.RootSubstitution
import OSR.Toolkit.TrinomialDerivatives

@[expose] public section
noncomputable section

/-! # Trinomial rewrites without direction selectors -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- The reciprocal rewrite does not need a direction of the order. -/
def rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign : CalculusRule :=
  { rubi01_02_03_01Rule001TrinomialPowerRewriting with
    id := "integration.rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p.m:1"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "p")] }

private theorem rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_of_laws [CharZero 𝕜] (L : InterpretationLaws I P) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.conditions rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.body rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.result rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.integrals := by
  refine L.same_integral (by decide) fun env hc x hF => ?_
  simp only [rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign, rubi01_02_03_01Rule001TrinomialPowerRewriting, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, Expr.closed, String.reduceEq, ne_eq,
      not_false_eq_true, Function.update_of_ne, Function.update_self, ite_true, true_and, and_true,
      Bool.and_false, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.cast_neg,
      Int.cast_one, Int.cast_ofNat, Int.cast_zero, IsDifferentiableTerm] at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "n" = n, env "c" = c, env "n2" = n2, env "p" = p at *
  obtain ⟨rfl, k1, rfl⟩ := hc
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  have hp1 := L.shift (v := x) (e := 2 * n) (r := P.pow x n ^ 2) 2 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hz1 : P.pow x n ^ (2 * k1) = (P.pow x n ^ k1) ^ 2 := zpow_eq_of_exponent_shift (n := k1) (L.pow_ne H5) 2 0
      (by ring) (by simp only [zpow_ofNat, pow_zero, mul_one])
  have hp2 := L.shift (v := x) (e := 2 * n * (k1 : 𝕜)) (r := (P.pow x n ^ k1) ^ 2) (2 * k1) 0 H5 rfl
      (by push_cast; ring) (by rw [hz1]; simp only [zpow_ofNat, pow_zero, mul_one])
  have hp3 := L.shift (v := x) (e := -1 * n) (r := (P.pow x n)⁻¹) (-1) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, pow_one, mul_one])
  have hp4 := L.shift (v := x) (e := -2 * n) (r := (P.pow x n ^ 2)⁻¹) (-2) 0 H5 rfl
      (by push_cast; ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  simp only [hp1.2, hp2.2, hp3.2, hp4.2] at H7 ⊢
  have hn1 : P.pow x n ^ 2 * c + P.pow x n * b + a ≠ 0 := fun h => (L.pow.ne_zero _ _ H7)
      (by linear_combination h)
  have hp5 := L.pow_eq_of_zpow_eq (v := a + b * P.pow x n + c * P.pow x n ^ 2) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1) k1 (L.pow.ne_zero _ _ H7)
      (by ring) (by
      rw [show a + b * P.pow x n + c * P.pow x n ^ 2 = (P.pow x n ^ 2 * c + P.pow x n * b + a) by
          ring, ])
  have hx1 : P.pow x n ≠ 0 := (L.pow_ne H5)
  have hn2 : c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ ≠ 0 := by
    rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ = ((P.pow x n ^ 2 * c + P.pow x n * b +
        a)) / (P.pow x n ^ 2) by (generalize P.pow x n = X1 at *; field_simp)]
    exact div_ne_zero (hn1) (pow_ne_zero _ (L.pow_ne H5))
  have hz2 : P.pow x n ^ (-(2 * k1)) = ((P.pow x n ^ k1) ^ 2)⁻¹ := zpow_eq_of_exponent_shift (n := k1)
      (L.pow_ne H5) (-2) 0 (by ring) (by simp only [zpow_neg, zpow_ofNat, pow_zero, mul_one])
  have hp6 := L.pow_eq_of_zpow_eq (v := c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹) (e := (k1 : 𝕜)) (r :=
      (P.pow x n ^ 2 * c + P.pow x n * b + a) ^ k1 * ((P.pow x n ^ k1) ^ 2)⁻¹) k1 (hn2)
      (by ring) (by
      rw [show c + b * (P.pow x n)⁻¹ + a * (P.pow x n ^ 2)⁻¹ =
          (P.pow x n ^ 2 * c + P.pow x n * b + a) * P.pow x n ^ (-2 : ℤ) by
          (generalize P.pow x n = X1 at *; field_simp), mul_zpow, ← zpow_mul (P.pow x n), show
            (-2 : ℤ) * k1 = -(2 * k1) by ring, hz2])
  simp only [hp5.2, hp6.2]
  refine ⟨⟨hp2.1, ⟨hp3.1, hp4.1⟩, hp6.1⟩, ?_⟩
  have hx2 : P.pow x n ^ k1 ≠ 0 := (zpow_ne_zero k1 (L.pow_ne H5))
  generalize P.pow x n = X1 at *
  generalize X1 ^ k1 = X2 at *
  generalize (X1 ^ 2 * c + X1 * b + a) ^ k1 = X3 at *
  field_simp

/-- The v4.16 copy has the same integrands and result. -/
def rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign : CalculusRule :=
  { rubi01_02_03_01Version4_16Rule001TrinomialPowerRewriting with
    id := "integration.rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:1"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")), .int (.var "p")] }

theorem rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_real : rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_complex : rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.complex

theorem rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_real : rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.real

theorem rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_complex : rubi01_02_03_01Version4_16Rule001TrinomialPowerRewritingAtEitherOrderSign.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| rubi01_02_03_01Rule001TrinomialPowerRewritingAtEitherOrderSign_holds_of_laws InterpretationLaws.complex

/-- Raising the trinomial order needs only the divisor written in the result. -/
def rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor : CalculusRule :=
  { rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate with
    id := "integration.rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:5"
    conditions := [.eq (.var "n2") (.app2 .mul (.int 2) (.var "n")),
      .ne (.app2 .mul (.app2 .mul (.app2 .mul (.var "a") (.var "n")) (.app2 .add (.var "p") (.int 1))) (.app2 .add (.pow (.var "b") (.int 2)) (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.int 4)) (.var "a")) (.var "c")))) (.int 0)] }

private theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_of_laws (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (combine : ∀ (u m n : 𝕜) (k : ℤ), P.powDefined u m → P.powDefined u n →
      P.powDefined u (m + n * k) ∧ P.pow u (m + n * k) = P.pow u m * P.pow u n ^ k) :
    ReductionHoldsForAllExponents I P "x" rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.conditions
      rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.body
      rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.result rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.integrals := by
  intro env hcs t hF
  simp [rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor, rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerate, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "n" = n, env "p" = p, env "n2" = n2 at *
  simp only [K.pow_two, K.pow_neg_one] at *
  obtain ⟨rfl, hk, hD⟩ := hcs
  obtain ⟨⟨ha, hn⟩, hp⟩ := id hk
  obtain ⟨⟨hN, hN2⟩, hT⟩ := hF
  have hN0 := hN.self_of_nhds
  have ht := K.ne_zero _ _ hN0
  have hT0 := K.ne_zero _ _ hT.self_of_nhds
  have hTi := hT.mono fun x h => K.defined_add_one h
  have hx2 := (Toolkit.pow_two_mul_eq_sq combine hN0).2
  refine ⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, fun Φ h1 => ⟨⟨⟨hN, ⟨hN, hN2⟩, hTi⟩, Or.inl ⟨hk, hD⟩⟩, ?_⟩⟩
  refine ((((((hasDerivAt_id' t).mul (((K.hasDerivAt_pow_div hN0).const_mul
    _).const_add _)).mul (Toolkit.hasDerivAt_pow_trinomial K hN0 hN2.self_of_nhds
      hTi.self_of_nhds)).mul_const _).neg).add (h1.const_mul _)).congr_deriv ?_
  simp only [Pi.mul_apply]
  rw [K.pow_add_one p hT0]
  generalize P.pow (a + b * P.pow t n + c * P.pow t (2 * n)) p = U
  rw [hx2] at hT0 ⊢
  generalize P.pow t n = Y at *
  generalize hz : a + b * Y + c * Y ^ 2 = z at *
  generalize hr : b ^ 2 + -(4 * a * c) = s at *
  field_simp
  subst hz hr
  ring

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_real : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.HoldsForAllExponents .real :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real Toolkit.real_pow_add_mul_intCast

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_off_all_cuts : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.HoldsOffAllCuts .complex :=
  rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex Toolkit.complex_pow_add_mul_intCast

theorem rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_complex : rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) rubi01_02_03_01Rule005TrinomialPowerReductionNondegenerateWithWrittenDivisor_holds_off_all_cuts

/-- A rational exponent with denominator one needs no special case. -/
def rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent : CalculusRule :=
  { rubi01_02_03_01Rule002TrinomialPowerSubstitution with
    id := "integration.rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent"
    legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.3 General/1.2.3.1 (a+b x^n+c x^(2 n))^p:10"
    conditions := [.rat (.var "n"), .eq (.var "n2") (.app2 .mul (.int 2) (.var "n"))] }

noncomputable def rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads : List HeadSemantics :=
  rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads

private theorem rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (L : PowersOfNaturalRootsLaw P) (D : DenominatorHeadHasItsMeaning I) :
    SubstitutionHoldsForAllExponents I P rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.x rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.conditions rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.body rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.result
      rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.integrals rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.substs :=
  substitutionHoldsForAllExponents_root K A D (.inl ⟨rfl, rfl⟩) (by decide) (fun _ hc => (hc _
  (List.mem_of_getElem? (i := 0) rfl)).2)
    fun env hc q v y w r => .variable_pow_denominator_sub_one_mul_of_root_substitution K r (.pow (.app2 _ (.app2 _ (.var rfl) (.app2 _ (.var rfl)
    (.root_pow K r))) (.app2 _ (.var rfl) (.any_power_of_root_substitution L r (r.evalWithPowers_two_mul_denominator_mul_variable (hc _ (List.mem_of_getElem?
    (i := 1) rfl)))))) (.var rfl) (by decide))

theorem rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent_holds_of_laws (PowerDerivativeLaws.realWithHeads E)
    (Toolkit.PowerAlgebraLaws.real_with_heads E) (PowersOfNaturalRootsLaw.realWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads]) _ rfl)⟩

theorem rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads, Heads.denominator], fun E hE => rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent_holds_of_laws (PowerDerivativeLaws.complexWithHeads E)
    (Toolkit.PowerAlgebraLaws.complex_with_heads E) (PowersOfNaturalRootsLaw.complexWithHeads E)
    (hE Heads.denominator (by simp [rubi01_02_03_01Rule002TrinomialPowerSubstitutionAtAnyRationalExponent.heads, rubi01_02_03_01Rule002TrinomialPowerSubstitution.heads]) _ rfl)⟩


end OSR.Rubi

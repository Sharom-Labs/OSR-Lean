module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules063To092WithPowersOfLinearAndQuadratic
public import OSR.Rubi.Chapter01.Section01_02_01_03.StatedRules093To118WithPowersOfLinear
import OSR.Toolkit.ReductionFormula

@[expose] public section
noncomputable section

/-! # Two affine factors with the same shifted exponent -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit

def rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal : CalculusRule := { rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:152"
  conditions := [.or (.int (.var "n")) (.or (.nint (.var "m"))
      (.ge (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))),
    .defined (.pow (.var "e") (.var "n")),
    .defined (.pow (.var "g") (.var "n")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The heads `rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.heads : List OSR.HeadSemantics := []

def rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex : CalculusRule := { rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:152"
  conditions := [.or (.int (.var "n")) (.or (.nint (.var "m"))
      (.ge (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "f")))) (.int 0))),
    .or (.int (.var "n")) (.or (.nint (.var "m"))
      (.gt (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.int 0))),
    .defined (.pow (.var "e") (.var "n")),
    .defined (.pow (.var "g") (.var "n")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The heads `rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads : List OSR.HeadSemantics := []

def rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal : CalculusRule := { rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:176"
  conditions := [.or (.int (.var "n")) (.or (.nint (.var "m"))
      (.ge (.app2 .mul (.var "d") (.var "g")) (.app2 .mul (.var "e") (.var "f")))),
    .defined (.pow (.var "e") (.var "n")),
    .defined (.pow (.var "g") (.var "n")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The heads `rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.heads : List OSR.HeadSemantics := []

def rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex : CalculusRule := { rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReduction with
  id := "integration.rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.3 (d+e x)^m (f+g x)^n (a+b x+c x^2)^p:176"
  conditions := [.or (.int (.var "n")) (.or (.nint (.var "m"))
      (.ge (.app2 .add (.var "d") (.app2 .mul (.int (-1)) (.app2 .mul (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.var "f")))) (.int 0))),
    .or (.int (.var "n")) (.or (.nint (.var "m"))
      (.gt (.app2 .mul (.var "e") (.pow (.var "g") (.int (-1)))) (.int 0))),
    .defined (.pow (.var "e") (.var "n")),
    .defined (.pow (.var "g") (.var "n")),
    .ne (.app2 .add (.app2 .add (.app2 .add (.var "m") (.var "n")) (.app2 .mul (.int 2) (.var "p"))) (.int 1)) (.int 0),
    .ne (.var "c") (.int 0)] }

/-- The heads `rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex` uses, with their registered meanings. -/
noncomputable def rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads : List OSR.HeadSemantics := []

private theorem affine_shift_holds {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P)
    {cs : List Condition}
    (guards : ∀ env, AllConditionsHold I P env cs →
      let U := fun x => env "d" + env "e" * x
      let V := fun x => env "f" + env "g" * x
      let m := env "m"; let n := env "n"
      (m + n + 2 * env "p" + 1) ≠ 0 ∧ env "c" ≠ 0 ∧
      P.powDefined (env "e") n ∧ P.powDefined (env "g") n ∧
      (∀ x, P.powDefined (U x) m → P.powDefined (V x) n → P.powDefined (U x) n)) :
    ReductionHoldsForAllExponents I P "x" cs rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.body rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.result rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction.integrals := by
  refine L.reduction_holds (derivative% rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction) rfl (by decide) fun env hc x hF => ?_
  have hg := guards env hc
  simp only [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReduction, AllConditionsHold, ConditionHolds, AllIntegrandsDefined, TermIsDefined, exprValue, assignmentWithIntegrals, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, Expr.closed, String.reduceEq, ne_eq, not_false_eq_true, Function.update_of_ne,
    Function.update_self, ite_true, ite_false, true_and, and_true, Bool.and_false, Bool.false_and,
    Bool.and_true, Bool.true_and, Bool.false_eq_true, false_and, false_or, Int.reduceNeg, Int.reduceLT, Int.reduceNegSucc,
    forall_const, forall_true_left, zpow_neg_one, zpow_neg, zpow_one, zpow_ofNat, pow_one, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Int.cast_zero, IsEmpty.forall_iff, OfNat.ofNat_ne_zero, one_ne_zero,
    neg_eq_zero, IsDifferentiableTerm, List.map_cons, List.map_nil] at hF ⊢
  generalize env "d" = d, env "e" = e, env "m" = m, env "f" = f, env "g" = g, env "n" = n, env "a" = a, env "b" = b, env "c" = c, env "p" = p at *
  obtain ⟨H1, H4, he, hg, hU⟩ := hg
  obtain ⟨⟨H5, H6⟩, H7⟩ := hF
  let u := d + e * x
  let Q := a + b * x + c * x ^ 2
  have hu := hU x H5 H6
  have hp3 := L.pow_eq_of_two_exponent_integer_shift 1 1 (-1) H5 hu (v := u)
    (e := m + n + -1 * 1) (r := P.pow u m * P.pow u n * u⁻¹) rfl
    (by push_cast; ring) (by simp [u, Q])
  have hp7 := L.pow_eq_of_two_exponent_integer_shift 1 1 (-2) H5 hu (v := u)
    (e := m + n + -1 * 1 + -1) (r := P.pow u m * P.pow u n * (u ^ 2)⁻¹) rfl
    (by push_cast; ring) (by simp [u, Q])
  have hp4 := L.shift 1 1 H7 (v := Q) (e := p + 1) (r := P.pow Q p * Q) rfl
    (by push_cast; ring) (by simp [u, Q])
  have hp5 := L.shift 1 (-1) he (e := n + -1 * 1) (r := P.pow e n * e⁻¹) rfl
    (by push_cast; ring) (by simp [u, Q])
  have hp8 := L.shift 1 0 H7 (v := Q) (e := p + 1 + -1) (r := P.pow Q p) rfl
    (by push_cast; ring) (by simp [u, Q])
  have hp10 := L.shift 1 (-2) hu (v := u) (e := n + -1 * 2) (r := P.pow u n * (u ^ 2)⁻¹) rfl
    (by push_cast; ring) (by simp [u, Q])
  dsimp [u, Q] at hp3 hp4 hp7 hp8 hp10 hu
  have hE := L.alg.ne_zero _ _ he
  have e0 := L.pow.ne_zero _ _ he
  simp only [hp3.2, hp4.2, hp5.2, hp7.2, hp8.2, hp10.2, and_true]
  refine ⟨⟨⟨H5, H7⟩, ⟨⟨he, H6⟩, hg, hu⟩, hg, hp10.1⟩,
    ⟨⟨⟨⟨hg, hp3.1⟩, hp4.1⟩, hp5.1, mul_ne_zero (mul_ne_zero H4 (mul_ne_zero hE (inv_ne_zero (e0)))) H1⟩,
      he, mul_ne_zero (mul_ne_zero H4 hE) H1⟩, ?_⟩
  simp only [← inv_pow]
  have hx2 : d + e * x ≠ 0 := L.pow.ne_zero _ _ H5
  generalize P.pow (d + e * x) m = X1 at *
  generalize P.pow (a + b * x + c * x ^ 2) p = X2 at *
  generalize P.pow (f + g * x) n = X3 at *
  generalize P.pow g n = X4 at *
  generalize P.pow (d + e * x) n = X5 at *
  generalize P.pow e n = X6 at *
  generalize eD1 : d + e * x = D1 at *
  generalize eD2 : m + n + 2 * p + 1 = D2 at *
  field_simp [hx2, e0, H1, H4, hE]
  subst eD1 eD2
  ring


theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal_holds_real :
    rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.heads], fun E _ => ?_⟩
  refine affine_shift_holds (InterpretationLaws.realWithHeads E) (cs := rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.conditions) fun env hc => ?_
  simp only [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    zpow_neg_one, zpow_neg, zpow_one, and_assoc] at hc
  obtain ⟨h, he, hg, hN, hC⟩ := hc
  refine ⟨hN, hC, he, hg, fun x hu hv => ?_⟩
  rcases h with ⟨j, hj⟩ | h
  · rw [hj]
    exact PowerDerivativeLaws.real.int_defined _ _ (PowerDerivativeLaws.real.ne_zero _ _ hu)
  rcases h with hm | horder
  · exact Or.inl (hu.resolve_right (fun h => hm h.2))
  · by_cases hn : ∃ j : ℤ, env "n" = j
    · obtain ⟨j, hj⟩ := hn
      rw [hj]
      exact PowerDerivativeLaws.real.int_defined _ _ (PowerDerivativeLaws.real.ne_zero _ _ hu)
    · refine Or.inl ?_
      have he := he.resolve_right (fun h => hn h.2)
      have hg := hg.resolve_right (fun h => hn h.2)
      have hv := hv.resolve_right (fun h => hn h.2)
      change 0 < env "d" + env "e" * x
      have H : env "e" * env "f" ≤ env "d" * env "g" := horder.elim le_of_lt (fun h => le_of_eq h.symm)
      apply pos_of_mul_pos_left _ hg.le
      nlinarith [mul_pos he hv]


theorem rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_off_all_cuts :
    rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.HoldsOffAllCutsWithHeads rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads], fun E _ => ?_⟩
  refine affine_shift_holds (InterpretationLaws.complexWithHeads E) (cs := rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.conditions) fun env hc => ?_
  simp only [rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, DefinedWithPowers, evalWithPowers, Expr.closed, Bool.false_eq_true,
    false_and, false_or, true_and, and_true, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat,
    zpow_neg_one, zpow_neg, zpow_one, and_assoc] at hc
  obtain ⟨h, hs, he, hg, hN, hC⟩ := hc
  refine ⟨hN, hC, he, hg, fun x hu hv => ?_⟩
  by_cases hn : ∃ j : ℤ, env "n" = j
  · obtain ⟨j, hj⟩ := hn
    rw [hj]
    exact PowerDerivativeLaws.complex.int_defined _ _ (PowerDerivativeLaws.complex.ne_zero _ _ hu)
  by_cases hm : ∃ j : ℤ, env "m" = j
  · obtain ⟨_, hδ⟩ := (h.resolve_left hn).resolve_left (fun h => h hm)
    obtain ⟨_, hp⟩ := (hs.resolve_left hn).resolve_left (fun h => h hm)
    have hg0 := PowerDerivativeLaws.complex.ne_zero _ _ hg
    let z := env "e" * (env "g")⁻¹
    let δ := env "d" + -1 * (z * env "f")
    have hδ0 : δ.im = 0 ∧ 0 ≤ δ.re := by
      rcases hδ with hδ | hδ
      · exact ⟨hδ.2.1, hδ.2.2.le⟩
      · change δ = 0 at hδ
        rw [hδ]
        simp
    have hfactor : env "d" + env "e" * x = z * (env "f" + env "g" * x) + δ := by
      dsimp [z, δ]
      field_simp
      ring
    obtain ⟨r, hr, hrz⟩ : ∃ r : ℝ, 0 < r ∧ z = r := ⟨z.re, hp.2.2, Complex.ext rfl hp.2.1⟩
    refine Or.inl ?_
    have hv := hv.resolve_right (fun h => hn h.2)
    change env "d" + env "e" * x ∈ Complex.slitPlane
    rw [hfactor, hrz, Complex.mem_slitPlane_iff]
    rw [Complex.mem_slitPlane_iff] at hv
    rcases hv with hv | hv
    · exact Or.inl (by simpa [Complex.mul_re, Complex.add_re] using add_pos_of_pos_of_nonneg (mul_pos hr hv) hδ0.2)
    · exact Or.inr (by simpa [Complex.mul_im, Complex.add_im, hδ0.1] using mul_ne_zero hr.ne' hv)

  · exact Or.inl (hu.resolve_right (fun h => hm h.2))


theorem rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal_holds_real :
    rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.HoldsForAllExponentsWithHeads rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal.heads .real := by
  exact rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersReal_holds_real

theorem rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_off_all_cuts :
    rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.HoldsOffAllCutsWithHeads rubi01_02_01_03Rule116TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex.heads .complex := by
  exact rubi01_02_01_03Rule090TwoLinearPowersTimesQuadraticPowerReductionDefinedAffinePowersComplex_holds_off_all_cuts

end OSR.Rubi

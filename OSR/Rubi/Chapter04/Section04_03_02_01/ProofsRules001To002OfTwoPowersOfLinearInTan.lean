module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_02_01.StatedRules001To021WithProductsOfPowerAndLinearInTan
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
noncomputable section

/-! # Rubi section 4.3.2.1: proofs (core v2 layout, docs/core-v2.md) -/

namespace OSR.Rubi

section
open OSR OSR.Calculus OSR.FractionalPower Filter Topology
variable {𝕜 : Type} [NontriviallyNormedField 𝕜]

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws [CharZero 𝕜] (I : FieldInterpretation 𝕜) (P : PowerExtension I) (K : PowerDerivativeLaws I P)
    (fc : TrigAndExpLaws I) :
    ReductionHoldsForAllExponents I P "x" rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.conditions
      rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.body rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.result
      rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.integrals := by
  intro env hcs t hF
  simp [rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues] at hcs hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f, env
    "m" = m, env "n" = n at *
  obtain ⟨q1, q2, ⟨M, hM⟩, ha, hc⟩ := hcs
  have hM := (I.toInt?_eq _ _).1 hM
  subst hM
  obtain ⟨⟨h4, h1⟩, -, h2⟩ := hF
  have h3 : ∀ᶠ x in 𝓝 t, I.cos (e + f * x) ≠ 0 := h4.mono fun x h => fc.tan_ne _ h
  have i1 : 2 * (M : 𝕜) = ((2 * M : ℤ) : 𝕜) := by
    push_cast
    ring
  simp only [K.pow_two] at q2
  simp only [i1, K.pow_int]
  have hv : ∀ᶠ x in 𝓝 t, I.fn .sec (e + f * x) ≠ 0 := h3.mono fun x h => by
    rw [fc.sec_eq]
    exact inv_ne_zero h
  have e2 : (a + b * I.tan (e + f * t)) ^ M * (c + d * I.tan (e + f * t)) ^ M =
      (a ^ M * c ^ M) * (I.fn .sec (e + f * t) ^ 2) ^ M := by
    by_cases hM0 : M = 0
    · simp [hM0]
    replace q1 : b * c + a * d = 0 := q1.resolve_left (Int.cast_ne_zero.2 hM0)
    replace q2 : a ^ 2 + b ^ 2 = 0 := q2.resolve_left (Int.cast_ne_zero.2 hM0)
    have hbd : b * d = a * c := by
      apply mul_left_cancel₀ ha
      linear_combination b * q1 - c * q2
    have e1 : ∀ x, I.cos (e + f * x) ≠ 0 → (a + b * I.tan (e + f * x)) * (c + d * I.tan (e + f * x))
      = (a * c) * I.fn .sec (e + f * x) ^ 2 := by
      intro x s0
      have hs := fc.sq (e + f * x)
      rw [fc.tan_eq, fc.sec_eq]
      field_simp
      linear_combination I.sin (e + f * x) ^ 2 * hbd + I.sin (e + f * x) * I.cos (e + f * x) * q1 + a
        * c * hs
    rw [← mul_zpow, e1 t h3.self_of_nhds, mul_zpow, mul_zpow]
  refine ⟨⟨⟨h3.mono fun x h => fc.sec_of _ h, hv.mono fun x h => K.int_defined _ _ h⟩, h4, h2.mono
    fun x h => K.defined_of_eq_add_int (-M) h (by push_cast; ring)⟩, fun Φ h =>
    ⟨⟨K.int_defined _ _ ha, K.int_defined _ _ hc⟩, ?_⟩⟩
  refine (h.const_mul _).congr_deriv ?_
  have v0 := hv.self_of_nhds
  have b1 := K.ne_zero _ _ h1.self_of_nhds
  have b2 := K.ne_zero _ _ h2.self_of_nhds
  rw [K.pow_eq_pow_mul_zpow (-M) b2 (show n + -(M : 𝕜) = n + ((-M : ℤ) : 𝕜) by push_cast; ring), zpow_neg,
    zpow_mul]
  have b3 := zpow_ne_zero M b2
  field_simp
  first
    | linear_combination -P.pow (c + d * I.tan (e + f * t)) n * e2
    | linear_combination P.pow (c + d * I.tan (e + f * t)) n * e2
    | grind

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_real : rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.HoldsForAllExponents .real :=
  rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.real PowerExtension.real PowerDerivativeLaws.real TrigAndExpLaws.real

theorem rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_complex : rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting.HoldsForAllExponents .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule001TwoPowersOfLinearInTanRewriting_holds_of_laws FieldInterpretation.complex PowerExtension.complex PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

/-! Integrands that are monomials in two functions of the argument. -/

section

open OSR OSR.Calculus OSR.FractionalPower

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.x rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.conditions rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.body rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.result
      rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.integrals rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 4) rfl))
    have h0a : env "a" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0c : env "c" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 6) rfl))
    have he1 : env "b" * env "c" + env "a" * env "d" = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have he : env "a" ^ 2 + env "b" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 1) rfl)).2.2
    have he3 : env "b" * env "d" = env "a" * env "c" := mul_left_cancel₀ h0a <| by
      linear_combination env "b" * he1 - env "c" * he
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.mul (.var (m := "a") (by decide) (by decide)) (.var (m :=
      "c") (by decide) (by decide))) (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hr0 : (env "a" + env "b" * I.tan u) ≠ 0 := (congrArg (fun w => env "a" + env "b" * I.tan
      w) hφ0) ▸ K.base_ne_zero_of_pow_defined (m := "m") (e := (.app2 .add (.var "a") (.app2 .mul (.var "b") (.app1 .tan
      (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))))))) (by decide) hF
    refine ⟨hcos, hcos, (env "a" + env "b" * I.tan u), (env "a" * env "c"), 1, hr0, (mul_ne_zero
      h0a h0c), one_ne_zero, by rw [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 1, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "a" + (env "b" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg1 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "a") (.app2 .mul (.var "b")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "a" + (env "b" * I.tan w))) hφ).trans g1
    have g3 : (env "c" + (env "d" * I.tan u)) = N.monomial (-1) 1 (-2) 0 := N.mon_of_mul ha (by
          rw [hb]
          simp only [zpow_ofNat]
          linear_combination I.tan u * he1 + I.tan u ^ 2 * he3)
      hq
    have vg3 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "c") (.app2 .mul (.var "d")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "c" + (env "d" * I.tan w))) hφ).trans g3
    exact MonomialQuotientValue.congr (.mul (.shift_exponent (m := "m") (z := -1) K (.app2 _ (S.var (by decide)) (.app2 _
      (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) vg1 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env
      "m" + (((-1 : ℤ) : 𝕜) * ((1 : ℤ) : 𝕜))) = env "m" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring)))
      (.shift_exponent (m := "n") (z := -1) K (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide))
      (.expression_to_variable (hT.trans hy.symm)))) vg3 ⟨trivial, ⟨trivial, trivial⟩⟩ (show (env "n" + (((-1 : ℤ) :
      𝕜) * ((1 : ℤ) : 𝕜))) = env "n" + ((-1 : ℤ) : 𝕜) from (by
          push_cast
          ring))))
      (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_02_01Rule002TwoPowersOfLinearInTanSubstitution_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

end

end OSR.Rubi

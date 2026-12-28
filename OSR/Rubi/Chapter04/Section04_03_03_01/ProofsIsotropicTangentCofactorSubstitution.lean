module

public import OSR.FractionalPower.Functions
public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_03_03_01.StatedRules001To031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.MonomialCarry

@[expose] public section
/-!
# Direct tangent substitution with an isotropic linear cofactor

For `A²+B²=0`, the product of the two conjugate linear factors
is `A² / cos²`. The tangent Jacobian cancels the cosine factor,
leaving `A²/f` outside the integral. The two source powers are
transported unchanged, so they need no order or parity tests.
-/

noncomputable section
namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The formula on the domain of the identity and its written scales. -/
def rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor : CalculusRule := { rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution with
  id := "integration.rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor"
  legacyId := some "rubi:4 Trig functions/4.3 Tangent/4.3.3.1 (a+b tan)^m (c+d tan)^n (A+B tan):15"
  conditions := [.eq (.app2 .add (.pow (.var "A") (.int 2)) (.pow (.var "B") (.int 2))) (.int 0),
    .ne (.var "A") (.int 0),
    .ne (.var "f") (.int 0)] }

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor_holds_of_laws {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I} (K : PowerDerivativeLaws I P)
    (A : TrigAndExpLaws I) :
    SubstitutionHoldsForAllExponents I P rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.x rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.conditions rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.body rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.result
      rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.integrals rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor.substs :=
  substitutionHoldsForAllExponents_of_trig_pair (by decide) (.tan A) fun env hc => by
    have h0f : env "f" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 2) rfl))
    have h0A : env "A" ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 1) rfl))
    have he : env "A" ^ 2 + env "B" ^ 2 = 0 := by simpa [evalWithPowers, K.pow_two] using (hc _
      (List.mem_of_getElem? (i := 0) rfl)).2.2
    have fr := TrigSubstitutionFrame.of_linear_argument (x := "x") (N := "I1") (e := "e") ⟨by decide, by decide⟩ ⟨by decide, by
      decide⟩ h0f one_ne_zero .one (.mul (.pow_int (z := 2) K (.var (m := "A") (by decide) (by
      decide)) h0A (.int 2) (by
          push_cast
          ring))
      (.inv K (.var (m := "f") (by decide) (by decide)) h0f))
    refine ⟨_, _, _, _, fr.trig_function_unscaled _, fun v hF => ?_⟩
    set u := env "e" + env "f" * v
    have hcos : I.cos u ≠ 0 := fr.cos_ne_zero_of_tan_occurs A (by decide) hF
    have hφ0 := (fr.arg _ (.update v)).2.trans (congrArg (fun w => env "e" + env "f" * w)
      (Function.update_self ..))
    have hq0 := (TrigPair.tan (P := P) A).square u hcos
    have hr1 : (env "A" + env "B" * I.tan u) * (env "A" - env "B" * I.tan u) = env "A" ^ 2 * I.cos
      u ^ (-2 : ℤ) := by
      linear_combination -I.tan u ^ 2 * he + env "A" ^ 2 * hq0
    have hr0 : (env "A" + env "B" * I.tan u) ≠ 0 :=
      left_ne_zero_of_mul (hr1 ▸ mul_ne_zero (pow_ne_zero 2 h0A) (zpow_ne_zero _ hcos))
    refine ⟨hcos, hcos, (env "A" + env "B" * I.tan u), (env "A"), 1, hr0, h0A, one_ne_zero, by rw
      [zpow_zero, zpow_zero], fun N ha hb hc' ht hφ => ⟨0, 2, ?_, ?_⟩⟩
    · rw [ha, hb]; field_simp
    have S := fr.substitutedVariableValue_of_eq v (1 * I.tan u) (I.tan u) (by rw [one_mul, one_mul])
    have hy : Function.update env "x" (1 * I.tan u) "x" = I.tan u := (Function.update_self
      ..).trans (one_mul _)
    have hT : evalWithPowers I P (Function.update env "x" v) (.app1 .tan (.app2 .add (.var "e") (.app2 .mul
      (.var "f") (.var "x")))) = I.tan u := congrArg (I.tan) hφ
    have hq := (TrigPair.tan (P := P) A).square u hcos
    rw [← hc'] at hq
    have g1 : (env "A" + ((((-1 : ℤ) : 𝕜) * env "B") * (1 * I.tan u))) = N.monomial (-1) 2 (-2) 0 :=
      N.mon_of_mul ha (by
          rw [hb]
          push_cast
          simp only [zpow_ofNat]
          linear_combination -I.tan u ^ 2 * he)
      hq
    have g2 : (env "A" + (env "B" * I.tan u)) = N.monomial 1 0 0 0 := N.eq_monomial_first_base ha
    have vg2 : evalWithPowers I P (Function.update env "x" v) (.app2 .add (.var "A") (.app2 .mul (.var "B")
      (.app1 .tan (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x")))))) = _ := (congrArg (fun
      w => (env "A" + (env "B" * I.tan w))) hφ).trans g2
    exact MonomialQuotientValue.congr (.div_factor_right (.mul_monomial_right vg2 (.of_equalValues (.app2 _ (.pow (.app2 _ (S.var (by
      decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans hy.symm)))) (S.var (by decide)) (by
      decide)) (.pow (.app2 _ (S.var (by decide)) (.app2 _ (S.var (by decide)) (.expression_to_variable (hT.trans
      hy.symm)))) (S.var (by decide)) (by decide))))) (.pow K ⟨⟨trivial, ⟨⟨trivial, trivial⟩,
      trivial⟩⟩, g1⟩ (.lit (-1)))) (by ring) (by ring) (by ring) (by ring)

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor_holds_complex : CalculusRule.HoldsForAllExponents rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor .complex := .of_off_all_cuts (by decide) <|
  rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor_holds_of_laws PowerDerivativeLaws.complex TrigAndExpLaws.complex

theorem rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor_instance_complex :
    let r := rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor
    let I := FieldInterpretation.complex
    let P := PowerExtension.complex
    let env : String → ℂ := fun s => if s = "B" then Complex.I else if s ∈ (["a", "c", "A", "f", "m"] : List String) then 1 else 0
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have K := PowerDerivativeLaws.complex
  norm_num [rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitutionWithIsotropicCofactor, rubi04_03_03_01Rule016TwoPowersOfLinearInTanTimesLinearInTanSubstitution,  ConditionHoldsWithPowers, DefinedWithPowers,
    evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, K.pow_two, Complex.one_mem_slitPlane, Complex.I_sq, Complex.ofReal_mem_slitPlane]

end OSR.Rubi

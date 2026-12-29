module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_07.StatedRules001To016WithPowersOfLinearAndQuadraticBinomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Linear numerators over a degenerate quadratic to the three-halves power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The zero-intercept primitive avoids inverting the coefficient that vanishes. -/
def rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept : CalculusRule :=
  {rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm with
    id := "integration.rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:3"
    result :=
      let F : Expr := .pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.int (-1))
      .app2 .mul F (.app2 .mul (.int (-1)) (.app2 .mul (.var "x")
        (.app2 .add (.app2 .mul (.var "c") (.pow (.int 2) (.int (-1)))) (.app2 .mul (.var "d") (.var "x")))))
    conditions := [.eq (.var "a") (.int 0)] }

private theorem zero_intercept {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.conditions
      rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.body rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.result := by
  intro env hc t hF
  simp only [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.mem_singleton, forall_eq,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), L.pow.pow_two, L.pow.pow_neg_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, true_and] at hc hF ⊢
  simp only [hc, zero_add, zero_mul, add_zero] at hF ⊢
  refine ⟨hF.mono fun v hv => ⟨hv, hv.1.2.1, trivial⟩, ?_⟩
  let b := env "b"
  let c := env "c"
  let d := env "d"
  let q : 𝕜 := 3 * 2⁻¹
  have H := hF.self_of_nhds
  have hp : P.powDefined (b * t ^ 2) q := by
    refine H.1.2.2.resolve_left ?_
    rintro ⟨_, k, hk, _⟩
    exact InterpretationLaws.not_exists_int_and_of_not_dvd (e := q) (Q := fun _ => True) 3 2
      (by decide) (by norm_num [q]) ⟨k, (I.toInt?_eq _ _).1 hk, trivial⟩
  have hbase : b * t ^ 2 ≠ 0 := L.pow.ne_zero _ _ hp
  have hu : P.pow (b * t ^ 2) q ≠ 0 := by
    rcases H.2 with ⟨_, k, hk, h⟩ | h
    · have hn : I.toInt? (-1 : 𝕜) = some (-1) := by exact_mod_cast I.toInt?_cast (-1)
      rw [hn] at hk
      cases hk
      exact h (by decide)
    · exact L.pow.ne_zero _ _ h
  have hf : HasDerivAt (fun v : 𝕜 => b * v ^ 2) (b * (2 * t)) t := by
    simpa using (((hasDerivAt_id' t).pow 2).const_mul b)
  have hd := (L.pow.hasDerivAt_comp_div (f := fun v : 𝕜 => b * v ^ 2) hp hf).inv hu
  have hL := ((hasDerivAt_id' t).const_mul d).const_add (c * 2⁻¹)
  have hG := ((hasDerivAt_id' t).mul hL).const_mul (-1)
  have hb := left_ne_zero_of_mul hbase
  have ht : t ≠ 0 := by intro h; simp [h] at hbase
  apply (hd.mul hG).congr_deriv
  change _ = (c + d * t) * (P.pow (b * t ^ 2) q)⁻¹
  simp only [Pi.mul_apply, mul_one, one_mul]
  change (-(q * P.pow (b * t ^ 2) q * (b * (2 * t)) / (b * t ^ 2)) /
      P.pow (b * t ^ 2) q ^ 2) * (-1 * (t * (c * 2⁻¹ + d * t))) +
    (P.pow (b * t ^ 2) q)⁻¹ * (-1 * (c * 2⁻¹ + d * t + t * d)) =
      (c + d * t) * (P.pow (b * t ^ 2) q)⁻¹
  generalize P.pow (b * t ^ 2) q = u at hu ⊢
  dsimp [q]
  field_simp
  ring

/-- The constant-base primitive avoids inverting the coefficient that vanishes. -/
def rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase : CalculusRule :=
  {rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm with
    id := "integration.rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase"
    legacyId := some "rubi@f7fa0fd7bfacd326bc9e125473c5bad41cfad4e4:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.7 (c+d x)^n (a+b x^2)^p.m:3"
    result :=
      let F : Expr := .pow (.pow (.app2 .add (.var "a") (.app2 .mul (.var "b") (.pow (.var "x") (.int (2))))) (.app2 .mul (.int (3)) (.pow (.int (2)) (.int (-1))))) (.int (-1))
      .app2 .mul F (.app2 .mul (.var "x")
        (.app2 .add (.var "c") (.app2 .mul (.app2 .mul (.var "d") (.pow (.int 2) (.int (-1)))) (.var "x"))))
    conditions := [.eq (.var "b") (.int 0)] }

private theorem constant_base {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    {I : FieldInterpretation 𝕜} {P : PowerExtension I} (L : InterpretationLaws I P) :
    AntiderivativeHoldsForAllExponents I P "x" rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase.conditions
      rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase.body rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase.result := by
  intro env hc t hF
  simp only [rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase, rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedForm,
    ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, List.mem_singleton, forall_eq,
    Function.update_self, Function.update_of_ne (by decide : "a" ≠ "x"),
    Function.update_of_ne (by decide : "b" ≠ "x"), Function.update_of_ne (by decide : "c" ≠ "x"),
    Function.update_of_ne (by decide : "d" ≠ "x"), L.pow.pow_two, L.pow.pow_neg_one,
    Int.cast_ofNat, Int.cast_neg, Int.cast_one, Int.cast_zero, one_mul, true_and] at hc hF ⊢
  simp only [hc, zero_add, zero_mul, add_zero] at hF ⊢
  refine ⟨hF.mono fun v hv => ⟨hv, hv.1.2.1, trivial⟩, ?_⟩
  have hd := ((hasDerivAt_id' t).const_mul (env "d" * (2 : 𝕜)⁻¹)).const_add (env "c")
  apply (((hasDerivAt_id' t).mul hd).const_mul (P.pow (env "a") (3 * 2⁻¹))⁻¹).congr_deriv
  generalize (P.pow (env "a") (3 * 2⁻¹))⁻¹ = u
  simp only [one_mul]
  field_simp
  ring

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept_holds_real :
    rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| zero_intercept InterpretationLaws.real

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept_holds_complex :
    rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtZeroIntercept.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| zero_intercept InterpretationLaws.complex

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase_holds_real :
    rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase.HoldsForAllExponents .real :=
  .of_off_all_cuts_real <| constant_base InterpretationLaws.real

theorem rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase_holds_complex :
    rubi01_01_02_07Rule003LinearOverQuadraticBinomialToThreeHalvesClosedFormAtConstantBase.HoldsForAllExponents .complex :=
  .of_off_all_cuts (by decide) <| constant_base InterpretationLaws.complex

end OSR.Rubi

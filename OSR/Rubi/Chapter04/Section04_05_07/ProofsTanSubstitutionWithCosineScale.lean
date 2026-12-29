module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter04.Section04_05_07.StatedRules003To029
import Mathlib.Analysis.Real.Pi.Bounds
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.Toolkit.PositiveFactor
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SubstitutionRule

@[expose] public section
noncomputable section

/-! # The cosine substitution for odd tangent powers with a reciprocal secant power -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- The power that is split by the cosine scale is `m+n p`, not `n`. -/
def rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale : CalculusRule :=
  { rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution with
    id := "integration.rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale"
    legacyId := some "rubi:4 Trig functions/4.5 Secant/4.5.7 (d trig)^m (a+b (c sec)^n)^p:32"
    conditions := [.ne (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0),
    .int (.app2 .mul (.app2 .add (.var "m") (.app2 .mul (.int (-1)) (.int 1))) (.pow (.int 2) (.int (-1)))),
    .int (.var "p"),
    .ne (.var "f") (.int 0),
    .or (.int (.app2 .add (.var "m") (.app2 .mul (.var "n") (.var "p")))) (.gt (.fn "ff" (.args [(.var "e"), (.var "f")])) (.int 0))] }

private theorem cosine_scale_value {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) (Z : PositiveFactor I P)
    {s c δ a b n : 𝕜} (j k : ℤ) (hδ : δ ≠ 0) (hs : s ≠ 0) (hc : c ≠ 0)
    (hn : P.powDefined c⁻¹ n) (hu : a + b * P.pow c⁻¹ n ≠ 0)
    (hscale : (∃ l : ℤ, (2*j+1 : ℤ) + n * k = (l : 𝕜)) ∨ I.lt 0 δ) :
    let m : 𝕜 := (2*j+1 : ℤ)
    let q := m + n * k
    let y := c * δ⁻¹
    P.powDefined δ (q - 1) ∧ P.powDefined c n ∧ P.powDefined y q ∧ b + a * P.pow c n ≠ 0 ∧
      (s * c⁻¹) ^ (2*j+1) * (a + b * P.pow c⁻¹ n) ^ k =
        (P.pow δ (q - 1))⁻¹ * ((s ^ 2) ^ j * (b + a * P.pow c n) ^ k * (P.pow y q)⁻¹) * (s * δ⁻¹) := by
  dsimp only
  let m : ℤ := 2*j+1
  let q : 𝕜 := (m : 𝕜) + n*k
  let y := c * δ⁻¹
  change P.powDefined δ (q - 1) ∧ P.powDefined c n ∧ P.powDefined y q ∧ b + a * P.pow c n ≠ 0 ∧
      (s * c⁻¹) ^ m * (a + b * P.pow c⁻¹ n) ^ k =
        (P.pow δ (q - 1))⁻¹ * ((s ^ 2) ^ j * (b + a * P.pow c n) ^ k * (P.pow y q)⁻¹) * (s * δ⁻¹)
  obtain ⟨hdn, en⟩ := J.inv _ _ (L.pow_neg_defined hn)
  rw [neg_neg, inv_inv] at hdn en
  rw [L.pow_neg hn] at en
  have nv := L.pow_ne hn
  have hu' : a + b * P.pow c⁻¹ n = (b + a * P.pow c n) * P.pow c⁻¹ n := by
    rw [en]
    linear_combination a * (mul_inv_cancel₀ nv).symm
  have hv := left_ne_zero_of_mul (hu' ▸ hu)
  obtain ⟨hq, eq⟩ := L.alg.add c (m : 𝕜) (n*k) (L.pow.int_defined _ _ hc) (L.alg.mul_int _ _ k hdn).1
  rw [L.pow.pow_int, (L.alg.mul_int _ _ k hdn).2, en, inv_zpow] at eq
  have hy : δ * y = c := by dsimp [y]; field_simp
  obtain ⟨hyq, ey⟩ := Z.pow_mul_of_int_or_pos L.pow L.alg hscale (hy ▸ hq)
  rw [hy] at ey
  have hδq := Z.powDefined_of_int_or_pos L.pow hscale hδ
  have hi : q - 1 = q + (-1 : ℤ) := by norm_num; ring
  have hδm := L.pow.defined_of_eq_add_int (-1) hδq hi
  refine ⟨hδm, hdn, hyq, hv, ?_⟩
  rw [L.pow.pow_eq_pow_mul_zpow (-1) hδ hi, zpow_neg_one, mul_inv_rev, inv_inv, hu', mul_zpow, mul_zpow, inv_zpow,
    ← zpow_natCast s 2, ← zpow_mul, show (↑(2 : ℕ) : ℤ) * j = m - 1 by dsimp [m]; ring, zpow_sub₀ hs]
  have ey' : (c ^ m)⁻¹ * P.pow c⁻¹ n ^ k = (P.pow δ q * P.pow y q)⁻¹ := by
    rw [← ey, eq, mul_inv_rev, inv_inv, mul_comm]
  calc
    _ = (s ^ m * (b + a * P.pow c n) ^ k) * ((c ^ m)⁻¹ * P.pow c⁻¹ n ^ k) := by ring
    _ = _ := by
      rw [ey', mul_inv_rev]
      field_simp

private theorem cosine_substitution_holds {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
    (L : InterpretationLaws I P) (J : PowerIdentities I P) (Z : PositiveFactor I P)
    (A : TrigAndExpLaws I) (S : TrigStrictDerivativeLaws I) :
    let r := rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale
    SubstitutionHoldsForAllExponents I P r.x r.conditions r.body r.result r.integrals r.substs := by
  dsimp only [rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale,
    rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution]
  refine L.substitution_holds_of_integrand_values fun env hcs => ?_
  have conv : ∀ cs, AllConditionsHold I P env cs → ∀ c ∈ cs, ConditionHoldsWithPowers I P env c := by
    intro cs
    induction cs with
    | nil => simp
    | cons c cs ih =>
      intro h d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · exact (L.conditionHoldsWithPowers_iff_conditionHolds _ _).2 h.1
      · exact ih h.2 _ hd
  have hc := conv _ hcs
  let D : Expr := .fn "ff" (.args [.var "e", .var "f"])
  let δ := evalWithPowers I P env D
  let q := env "m" + env "n" * env "p"
  let f := env "f"
  let u := fun x => env "e" + f*x
  have hD := (hc _ (List.mem_of_getElem? (i := 0) rfl)).1
  have hδ : δ ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 0) rfl))
  have hf : f ≠ 0 := evalWithPowers_ne_zero_of_condition (hc _ (List.mem_of_getElem? (i := 3) rfl))
  obtain ⟨j, hj⟩ := exists_odd_int_eq_parameter L.pow (m := "m") (hc _ (List.mem_of_getElem? (i := 1) rfl))
  obtain ⟨k, hk⟩ : ∃ k : ℤ, env "p" = k := (hc _ (List.mem_of_getElem? (i := 2) rfl)).2.imp fun _ => (I.toInt?_eq _ _).1
  have hscale : (∃ l : ℤ, q = l) ∨ I.lt 0 δ := by
    refine (hc _ (List.mem_of_getElem? (i := 4) rfl)).imp (fun h => h.2.imp fun _ h => (I.toInt?_eq _ _).1 h) ?_
    intro h
    simpa [evalWithPowers, δ, D] using h.2.2
  refine ⟨-(f * P.pow δ (q - 1))⁻¹, fun v => I.cos (u v) * δ⁻¹, ?_, fun t hF => ?_⟩
  · intro v
    simp [exprValue, evalWithPowers, u, f, δ, D, evalArgumentsWithPowers, L.pow_int, zpow_neg_one]
  have hFt := hF.self_of_nhds
  replace hFt := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hFt
  simp only [DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, Function.update_self, Function.update_of_ne,
    String.reduceEq, ne_eq, not_false_eq_true, true_and, and_true, Expr.closed, Bool.and_false, Bool.and_true, Bool.false_eq_true, false_and, false_or] at hFt
  obtain ⟨⟨htan, htanp⟩, ⟨⟨hsec, hn⟩, hp⟩⟩ := hFt
  have hcos := A.sec_ne _ hsec
  have hsin := left_ne_zero_of_mul (A.tan_eq _ ▸ L.pow.ne_zero _ _ htanp)
  have hc' := A.sq (u t)
  have hu' := L.pow.ne_zero _ _ hp
  rw [A.sec_eq] at hn hu'
  obtain ⟨hdq, hcn, hy, hv, he⟩ := cosine_scale_value L J Z j k hδ hsin hcos hn hu' (by simpa [q, hj, hk] using hscale)
  have hd := ((S.cos (u t)).comp t (hasStrictDerivAt_affine (env "e") f t)).mul_const δ⁻¹
  have hdef : I.ext.fnDefined "ff" [env "e", f] := hD.2
  have hj' : (2 : 𝕜) * (j : 𝕜) * 2⁻¹ = j := by ring
  have hq : (2 : 𝕜) * (j : 𝕜) + 1 + env "n" * (k : 𝕜) = q := by simp [q, hj, hk]
  have hy' : δ * (I.cos (u t) * δ⁻¹) = I.cos (u t) := by field_simp
  have hsq : 1 - δ ^ 2 * (I.cos (u t) * δ⁻¹) ^ 2 = I.sin (u t) ^ 2 := by
    rw [← mul_pow, hy']
    linear_combination -hc'
  have hQ : P.powDefined δ (q - 1) := by simpa [q, hj, hk] using hdq
  have eδ : I.ext.fn "ff" [env "e", f] = δ := rfl
  have eu : env "e" + f * t = u t := rfl
  have ef : env "f" = f := rfl
  have hm' : (2 : 𝕜) * (j : 𝕜) + 1 = ((2*j+1 : ℤ) : 𝕜) := by push_cast; ring
  refine ⟨(-I.sin (u t) * f) * δ⁻¹, ?_, hd, mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hsin) hf) (inv_ne_zero hδ), ?_, ?_, fun z => ?_⟩
  all_goals simp [TermIsDefined, exprValue, evalWithPowers, evalArgumentsWithPowers, DefinedArgumentsWithPowers,
    DefinedWithPowers, L.pow_int, zpow_neg_one, hdef, eδ, eu, ef, hδ, hf, hj, hk,
    hj', hq, hy', hsq, ← sub_eq_add_neg, hQ, L.pow_ne hQ]
  · have hY : P.powDefined (I.cos (u t) * δ⁻¹) q := by simpa [q, hj, hk] using hy
    exact ⟨⟨L.pow.int_defined _ _ (pow_ne_zero 2 hsin), hcn, L.pow.int_defined _ _ hv⟩,
      hY, L.pow_ne hY⟩
  · rw [hm', L.pow.pow_int, A.tan_eq, A.sec_eq]
    have he' : (I.sin (u t) * (I.cos (u t))⁻¹) ^ (2*j+1) *
        (env "a" + env "b" * P.pow (I.cos (u t))⁻¹ (env "n")) ^ k =
      (P.pow δ (q-1))⁻¹ * ((I.sin (u t)^2)^j * (env "b" + env "a" * P.pow (I.cos (u t)) (env "n"))^k *
        (P.pow (I.cos (u t)*δ⁻¹) q)⁻¹) * (I.sin (u t)*δ⁻¹) := by
      simpa [q, hj, hk] using he
    rw [he']
    field_simp

noncomputable def rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale.heads : List HeadSemantics := []

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale .real :=
  .of_off_all_cuts_real ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale.heads], fun E _ =>
    cosine_substitution_holds (InterpretationLaws.realWithHeads E) (PowerIdentities.realWithHeads E)
      (PositiveFactor.realWithHeads E) (TrigAndExpLaws.realWithHeads E) (TrigStrictDerivativeLaws.realWithHeads E)⟩

theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale.heads rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale .complex :=
  .of_off_all_cuts (by decide) ⟨by simp [AllHeadsHaveMeaning, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale.heads], fun E _ =>
    cosine_substitution_holds (InterpretationLaws.complexWithHeads E) (PowerIdentities.complexWithHeads E)
      (PositiveFactor.complexWithHeads E) (TrigAndExpLaws.complexWithHeads E) (TrigStrictDerivativeLaws.complexWithHeads E)⟩

/-- A positive scale and a nonintegral secant order, with a defined tangent source. -/
theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale_instance_real :
    let r := rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with fn := fun _ _ => 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    let env : String → ℝ := fun s => if s = "m" then 3 else if s = "n" then 1 / 2 else if s = "a" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsec : 0 < (Real.cos 1)⁻¹ := inv_pos.2 hc
  norm_num [rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.real, PowerExtension.realWithHeads,
    PowerExtension.real, intValue?_eq_some_iff, RealFunctions.sec, hc.ne', ht, hsec]
  exact .inl (Real.rpow_pos_of_pos hsec _)

/-- A positive scale and a nonintegral secant order, with a defined tangent source. -/
theorem rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale_instance_complex :
    let r := rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale
    let E : HeadInterpretation ℂ := { HeadInterpretation.none with fn := fun _ _ => 2, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let env : String → ℂ := fun s => if s = "m" then 3 else if s = "n" then 1 / 2 else if s = "a" then 0 else 1
    (∀ c ∈ r.conditions, ConditionHoldsWithPowers I P env c) ∧
      DefinedWithPowers I P (Function.update env "x" 0) r.body := by
  have hs : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos 1 := Real.cos_one_pos
  have ht : 0 < Real.tan 1 := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hs hc
  have hsec : 0 < (Real.cos 1)⁻¹ := inv_pos.2 hc
  have hc' : Complex.cos 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]; exact hc
  have ht' : Complex.tan 1 ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_tan, Complex.ofReal_mem_slitPlane]; exact ht
  have hsec' : (Complex.cos 1)⁻¹ ∈ Complex.slitPlane := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_cos, ← Complex.ofReal_inv, Complex.ofReal_mem_slitPlane]; exact hsec
  norm_num [rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitutionWithCosineScale, rubi04_05_07Rule019TanPowerTimesPowerOfBinomialInSecSubstitution,
    ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers,
    FieldInterpretation.withHeadInterpretation, FieldInterpretation.complex, PowerExtension.complexWithHeads,
    PowerExtension.complex, intValue?_eq_some_iff, ComplexFunctions.sec, Complex.slitPlane_ne_zero hc', ht', hsec']
  refine ⟨⟨1, ?_⟩, .inr ⟨1, by norm_num⟩⟩
  rw [Complex.cpow_neg_one]
  norm_num

end OSR.Rubi

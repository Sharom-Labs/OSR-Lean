module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_01_02_01.StatedRule031
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.Hypergeometric2F1Calc
import OSR.Toolkit.LawsWithHeads
import OSR.Toolkit.LinearCombination

@[expose] public section
noncomputable section

/-! # Terminating or off-cut quadratic hypergeometric primitives -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

def rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger : CalculusRule := { rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm with
  id := "integration.rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:32"
  conditions := [.gt (.var "a") (.int 0),
    .or (.eq (.var "b") (.int 0)) (.or (.nint (.var "p")) (.ge (.var "p") (.int 0)))] }

noncomputable def rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.heads : List HeadSemantics := rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.heads

/-- Over the reals, a nonnegative slope prevents the argument from reaching the cut. -/
def rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope : CalculusRule := { rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger with
  id := "integration.rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope"
  legacyId := some "rubi:1 Algebraic functions/1.1 Binomial products/1.1.2 Quadratic/1.1.2.1 (a+b x^2)^p:32"
  conditions := [.gt (.var "a") (.int 0),
    .or (.ge (.var "b") (.int 0)) (.or (.nint (.var "p")) (.ge (.var "p") (.int 0)))] }

noncomputable def rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope.heads : List HeadSemantics := rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.heads

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}
  {F : 𝕜 → 𝕜 → 𝕜 → 𝕜 → 𝕜} {Off : 𝕜 → Prop}

private theorem quadratic_primitive [CharZero 𝕜] (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P) (H : Hypergeometric2F1DerivativeLaws I P F Off)
    (nonneg : ∀ k : ℤ, I.lt 0 (k : 𝕜) → 0 ≤ k)
    {safe : Condition} (offSafe : ∀ env a b, I.lt 0 a → env "b" = b →
      ConditionHoldsWithPowers I P env safe → ∀ v : 𝕜, Off (-(b * v ^ 2 * a⁻¹))) :
    AntiderivativeHoldsForAllExponents I P "x"
      [.gt (.var "a") (.int 0), .or safe (.or (.nint (.var "p")) (.ge (.var "p") (.int 0)))]
      rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.body rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.result := by
  intro env hcs t hF
  simp [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, H.head, H.dom, I.toInt?_eq, K.pow_neg_one, K.pow_two] at hcs hF ⊢
  obtain ⟨ha, hs⟩ := hcs
  have hp : (∀ v : 𝕜, Off (-(env "b" * v ^ 2 * (env "a")⁻¹))) ∨
      (∀ k : ℤ, env "p" ≠ k) ∨ I.lt 0 (env "p") ∨ env "p" = 0 :=
    hs.imp (fun hb => offSafe env _ _ ha rfl hb) id
  generalize env "a" = a, env "b" = b, env "p" = p at *
  have ha0 := (H.inv_pos a ha).2
  have key (v : 𝕜) (hv : P.powDefined (a + b * v ^ 2) p) :
      let z : 𝕜 → 𝕜 := fun u => -(b * u ^ 2 * a⁻¹)
      Hypergeometric2F1Domain Off (-p) 2⁻¹ (2⁻¹ + 1) (z v) ∧
        ∃ F', HasDerivAt (fun u => F (-p) 2⁻¹ (2⁻¹ + 1) (z u))
          (F' * -(b * (2 * v) * a⁻¹)) v ∧
          z v * F' + 2⁻¹ * F (-p) 2⁻¹ (2⁻¹ + 1) (z v) = 2⁻¹ * P.pow (1 - z v) p := by
    let z : 𝕜 → 𝕜 := fun v => -(b * v ^ 2 * a⁻¹)
    have hz := (((hasDerivAt_pow 2 v).const_mul b).mul_const a⁻¹).fun_neg
    have hz' : 1 - z v = a⁻¹ * (a + b * v ^ 2) := by dsimp [z]; field_simp; ring
    have hd : P.powDefined (1 - z v) p := hz' ▸ (H.split A ha hv).1
    have ho : Off (z v) ∨ IsNonpositiveInteger (-p) := by
      rcases hp with hs | hp
      · exact Or.inl (hs v)
      by_cases hi : ∃ k : ℤ, p = k
      · obtain ⟨k, rfl⟩ := hi
        have hk : 0 ≤ k := by
          rcases hp with hp | hp
          · exact (hp k rfl).elim
          · rcases hp with hp | hp
            · exact nonneg k hp
            · exact le_of_eq (by exact_mod_cast hp.symm)
        exact Or.inr ⟨k.toNat, by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk]⟩
      · exact Or.inl (by simpa using H.off _ _ hd (fun k h => hi ⟨k, h⟩))
    have hb := Hypergeometric2F1DerivativeLaws.half_not_isNonpositiveInteger (𝕜 := 𝕜) (h := 2⁻¹) (by field_simp)
    obtain ⟨F', hD, hEq⟩ := H.deriv (-p) 2⁻¹ (z v) hb ho
    exact ⟨Or.inl ⟨rfl, hb, ho⟩, F', hD.comp v (by simpa using hz), by simpa only [neg_neg] using hEq⟩
  obtain ⟨h1, F', h2, h3⟩ := key t hF.self_of_nhds
  obtain ⟨-, d1, e1⟩ := H.split A ha hF.self_of_nhds
  refine ⟨⟨d1, Or.inl ha0, hF.mono fun v hv => (key v hv).1⟩,
    (((hasDerivAt_id' t).const_mul (P.pow a p)).fun_mul h2).congr_deriv ?_⟩
  have e2 : 1 - -(b * t ^ 2 * a⁻¹) = a⁻¹ * (a + b * t ^ 2) := by field_simp; ring
  rw [e2] at h3
  rw [e1]
  have h20 : (2 : 𝕜) * 2⁻¹ = 1 := by field_simp
  push_cast
  linear_combination (2 * P.pow a p) * h3 +
    P.pow a p * (P.pow (a⁻¹ * (a + b * t ^ 2)) p - F (-p) 2⁻¹ (2⁻¹ + 1) (-(b * t ^ 2 * a⁻¹))) * h20

theorem rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.heads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => quadratic_primitive (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.heads, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.heads]) hE)
    (fun k hk => by exact_mod_cast (le_of_lt hk : (0 : ℝ) ≤ k))
    (safe := .eq (.var "b") (.int 0)) (fun env a b _ he hb v => by
      have h : env "b" = 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hb
      simp [← he, h])⟩

theorem rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.heads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger .complex := .of_off_all_cuts (by decide) <|
  ⟨hypergeometric2F1_allHeadsHaveMeaning_complex, fun E hE => quadratic_primitive (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (Hypergeometric2F1DerivativeLaws.complex (by simp [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.heads, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.heads]) hE)
    (fun k hk => by
      have h : 0 < ((k : ℂ).re) := hk.2.2
      exact_mod_cast le_of_lt h)
    (safe := .eq (.var "b") (.int 0)) (fun env a b _ he hb v => by
      have h : env "b" = 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hb
      simp [← he, h, Complex.mem_slitPlane_iff])⟩


theorem rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope.heads rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope .real :=
  ⟨hypergeometric2F1_allHeadsHaveMeaning_real, fun E hE => quadratic_primitive (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E)
    (Hypergeometric2F1DerivativeLaws.real (by simp [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope.heads, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm.heads]) hE)
    (fun k hk => by exact_mod_cast (le_of_lt hk : (0 : ℝ) ≤ k))
    (safe := .ge (.var "b") (.int 0)) (fun env a b ha he hb v => by
      have hb' : 0 < env "b" ∨ env "b" = 0 := by simpa [ConditionHoldsWithPowers, evalWithPowers, DefinedWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real] using hb
      have h : 0 ≤ b := he ▸ hb'.elim le_of_lt (fun h => h ▸ le_rfl)
      have ha' : 0 < a := ha
      have := mul_nonneg (mul_nonneg h (sq_nonneg v)) (inv_nonneg.mpr ha'.le)
      linarith)⟩


example :
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let env : String → ℝ := fun k => if k = "p" then (2) else if k = "b" then (-2) else 1
    AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.conditions ∧
    TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.body := by
  norm_num [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger,
    rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, exprValue, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads]
  exact ⟨2, by norm_num⟩

example :
    let E : HeadInterpretation ℂ := HeadInterpretation.none
    let env : String → ℂ := fun k => if k = "p" then (-1) else if k = "b" then (0) else 1
    AllConditionsHold (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.conditions ∧
    TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger.body := by
  norm_num [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger,
    rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, exprValue, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.complex, PowerExtension.complexWithHeads, Complex.mem_slitPlane_iff]

example :
    let E : HeadInterpretation ℝ := HeadInterpretation.none
    let env : String → ℝ := fun k => if k = "p" then (-1) else if k = "b" then (1) else 1
    AllConditionsHold (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope.conditions ∧
    TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E)
      env rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope.body := by
  norm_num [rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeSlope, rubi01_01_02_01Rule031QuadraticBinomialPowerClosedFormNonnegativeOrNoninteger,
    rubi01_01_02_01Rule031QuadraticBinomialPowerClosedForm, AllConditionsHold, ConditionHolds, TermIsDefined, DefinedWithPowers, DefinedArgumentsWithPowers,
    evalWithPowers, evalArgumentsWithPowers, eval, exprValue, FieldInterpretation.withHeadInterpretation,
    FieldInterpretation.real, PowerExtension.realWithHeads, Complex.mem_slitPlane_iff]

/-- At `a = 1, b = -1, p = -1, x = 2`, the input base is `-3` but the
nonterminating hypergeometric head is evaluated at `4`, on its cut. -/
example : ¬Hypergeometric2F1Domain (𝕜 := ℝ) (· < 1) 1 (1 / 2) (3 / 2) 4 := by
  norm_num [Hypergeometric2F1Domain, IsNonpositiveInteger]
  intro _ n h
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

end OSR.Rubi

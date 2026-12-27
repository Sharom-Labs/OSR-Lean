module

public import OSR.FractionalPower.PrincipalValues.RulesWithCutConditions
public import OSR.Rubi.Chapter08.Section08_01.StatedRules001To024OfPowersOfErfErfcAndErfi
public import OSR.Toolkit.ErrorIntegrals
public import OSR.Toolkit.ReductionScale
import Mathlib.Data.String.Basic
import OSR.FractionalPower.WithExt
import OSR.Rubi.Stated.Common
import OSR.Toolkit.ElementaryDerivatives
import OSR.Toolkit.LawsWithHeads

@[expose] public section
noncomputable section

/-! # Scaling substitutions for affine powers times squared error functions -/

namespace OSR.Rubi
open OSR OSR.Calculus OSR.FractionalPower OSR.Rubi.Stated.Common OSR.Toolkit Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

private theorem scale_affine_power (K : PowerDerivativeLaws I P) (A : PowerAlgebraLaws I P)
    (S : PositiveScaleLaws I P) {a b c d m t : 𝕜} (hb : b ≠ 0)
    (hscale : (∃ k : ℤ, m = k) ∨ I.lt 0 b) (hs : P.powDefined (c + d * t) m) :
    P.powDefined (b * c + -(a * d) + d * (a + b * t)) m ∧
    P.powDefined b (m + 1) ∧ P.pow b (m + 1) ≠ 0 ∧
    (P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b) =
      P.pow (c + d * t) m := by
  have e : b * c + -(a * d) + d * (a + b * t) = b * (c + d * t) := by ring
  have h := S.scale b (c + d * t) m hscale hb hs
  obtain ⟨hb₀, hsplit⟩ := A.mul_base b (c + d * t) m hscale h hs
  have hb₁ := K.defined_of_eq_add_int 1 hb₀ (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  refine ⟨e ▸ h, hb₁, A.ne_zero _ _ hb₁, ?_⟩
  rw [e, hsplit, K.pow_add_one _ hb]
  have hn := A.ne_zero _ _ hb₀
  field_simp


/-- The written substitution for RUBI 8.1 #19, where the affine scale splits from the power. -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling : CalculusRule := { rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution with
  id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:19"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.conditions rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.body rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.result rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.integrals
        rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hscale hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfHeadHasItsMeaning.real (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

/-- The written substitution for RUBI 8.1 #20, where the affine scale splits from the power. -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling : CalculusRule := { rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution with
  id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:20"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.conditions rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.body rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.result rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.integrals
        rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hscale hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfcHeadHasItsMeaning.real (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

/-- The written substitution for RUBI 8.1 #21, where the affine scale splits from the power. -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling : CalculusRule := { rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution with
  id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:21"
  conditions := [.ne (.var "b") (.int 0), .or (.int (.var "m")) (.gt (.var "b") (.int 0))] }

noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads : List HeadSemantics := rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) (S : PositiveScaleLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.conditions rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.body rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.result rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.integrals
        rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.substs := by
  intro env hcs t hF
  simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEi.head,
      hEi.dom, I.toInt?_eq,
    K.pow_neg_one, K.pow_two]
    at hcs hF ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨hb, hscale⟩ := hcs
  obtain ⟨h, hcoef, hne, hsplit⟩ :=
    scale_affine_power K A S (a := a) hb hscale hF.self_of_nhds
  refine ⟨K.defined_affine_nhds h, fun Φ H1 => ⟨⟨hcoef, .inl hne⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  calc
    _ = ((P.pow b (m + 1))⁻¹ * (P.pow (b * c + -(a * d) + d * (a + b * t)) m * b)) *
        (G (a + b * t)) ^ 2 := by ring
    _ = _ := by rw [hsplit]

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling_holds_real : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.realWithHeads E) (PowerAlgebraLaws.real_with_heads E) (PositiveScaleLaws.realWithHeads E)
    (ErfiHeadHasItsMeaning.real (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling .complex := .of_off_all_cuts (by decide) <|
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E) (PositiveScaleLaws.complexWithHeads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithPowerScaling.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

/-- When d = 0, the printed substitution only splits the power of the constant b c. -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution with
  id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:19"
  conditions := [.eq (.var "d") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m")))] }

noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {G : 𝕜 → 𝕜} (hE : ErfHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.conditions rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.body rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.result rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.integrals
        rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t _
  simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hE.head,
      hE.dom,
    K.pow_neg_one, K.pow_two]
    at hcs ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbc, ⟨hb, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb₀ := K.ne_zero _ _ hb
  have hb₁ := K.defined_of_eq_add_int 1 hb (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have hn := A.ne_zero _ _ hb
  refine ⟨Eventually.of_forall (fun _ => hbc), fun Φ H1 => ⟨⟨hb₁, .inl (A.ne_zero _ _ hb₁)⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb₀]
  field_simp

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads, Heads.erf], fun E hE => rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (ErfHeadHasItsMeaning.complex (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads

theorem rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule019LinearPowerTimesErfSquaredSubstitution.heads] <;> decide) rubi08_01Rule019LinearPowerTimesErfSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts

/-- When d = 0, the printed substitution only splits the power of the constant b c. -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution with
  id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:20"
  conditions := [.eq (.var "d") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m")))] }

noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {G : 𝕜 → 𝕜} (hEc : ErfcHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.conditions rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.body rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.result rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.integrals
        rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t _
  simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEc.head,
      hEc.dom,
    K.pow_neg_one, K.pow_two]
    at hcs ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbc, ⟨hb, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb₀ := K.ne_zero _ _ hb
  have hb₁ := K.defined_of_eq_add_int 1 hb (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have hn := A.ne_zero _ _ hb
  refine ⟨Eventually.of_forall (fun _ => hbc), fun Φ H1 => ⟨⟨hb₁, .inl (A.ne_zero _ _ hb₁)⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb₀]
  field_simp

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads, Heads.erfc], fun E hE => rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (ErfcHeadHasItsMeaning.complex (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads

theorem rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitution.heads] <;> decide) rubi08_01Rule020LinearPowerTimesErfcSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts

/-- When d = 0, the printed substitution only splits the power of the constant b c. -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase : CalculusRule := { rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution with
  id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase"
  legacyId := some "rubi:8 Special functions/8.1 Error functions:21"
  conditions := [.eq (.var "d") (.int 0),
    .eq (.pow (.app2 .mul (.var "b") (.var "c")) (.var "m"))
      (.app2 .mul (.pow (.var "b") (.var "m")) (.pow (.var "c") (.var "m")))] }

noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads : List HeadSemantics := rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase_holds_of_laws (K : PowerDerivativeLaws I P)
    (A : PowerAlgebraLaws I P) {G : 𝕜 → 𝕜} (hEi : ErfiHeadHasItsMeaning I G) :
    SubstitutionHoldsForAllExponents I P "x" rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.conditions rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.body rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.result rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.integrals
        rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.substs := by
  intro env hcs t _
  simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution, ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers, evalArgumentsWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers, hEi.head,
      hEi.dom,
    K.pow_neg_one, K.pow_two]
    at hcs ⊢
  generalize env "c" = c, env "d" = d, env "m" = m, env "a" = a, env "b" = b at *
  obtain ⟨rfl, hbc, ⟨hb, _⟩, hsplit⟩ := hcs
  simp only [mul_zero, neg_zero, zero_mul, add_zero] at *
  have hb₀ := K.ne_zero _ _ hb
  have hb₁ := K.defined_of_eq_add_int 1 hb (show m + 1 = m + ((1 : ℤ) : 𝕜) by simp)
  have hn := A.ne_zero _ _ hb
  refine ⟨Eventually.of_forall (fun _ => hbc), fun Φ H1 => ⟨⟨hb₁, .inl (A.ne_zero _ _ hb₁)⟩, ?_⟩⟩
  refine ((H1.comp t hasDerivAt_const_add_const_mul).const_mul (P.pow b (m + 1))⁻¹).congr_deriv ?_
  rw [hsplit, K.pow_add_one _ hb₀]
  field_simp

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts : CalculusRule.HoldsOffAllCutsWithHeads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase .complex :=
  ⟨by simp [AllHeadsHaveMeaning, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads, Heads.erfi], fun E hE => rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase_holds_of_laws (PowerDerivativeLaws.complexWithHeads E) (PowerAlgebraLaws.complex_with_heads E)
    (ErfiHeadHasItsMeaning.complex (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads]) hE)⟩

open OSR.Calculus in
/-- `rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase`, with a condition for each constant under a root or a power: it is off the cut `(-∞, 0]`, or the root is 0, or the
exponent an integer. -/
def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut : CalculusRule := { OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.withConstantsOffCut with id := "integration.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut" }

/-- The heads of `rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut`. -/
noncomputable def rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads : List OSR.HeadSemantics := OSR.Heads.offCutComplex :: rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads

theorem rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut_holds_complex : OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.HoldsForAllExponentsWithHeads OSR.Rubi.rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBaseWithConstantsOffCut.heads .complex :=
  OSR.FractionalPower.holdsForAllExponentsWithHeads_withConstantsOffCut rfl (by decide) (by simp [rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase.heads, rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitution.heads] <;> decide) rubi08_01Rule021LinearPowerTimesErfiSquaredSubstitutionWithConstantPowerBase_holds_off_all_cuts

end OSR.Rubi

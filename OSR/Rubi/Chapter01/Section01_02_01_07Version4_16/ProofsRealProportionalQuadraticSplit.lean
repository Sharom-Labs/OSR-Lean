module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedLocallyConstantFactor
public import OSR.Rubi.Chapter01.Section01_02_01_07Version4_16.StatedVersion4_16Rules001To032
public import OSR.Toolkit.LocallyConstantBases
public import OSR.Heads.Comparison
import Mathlib.Data.String.Basic
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.RealArbitraryScaleSplit
import OSR.Toolkit.LocallyConstantRatios
import OSR.Toolkit.SubstitutionPowers

@[expose] public noncomputable section

/-! # Proportional quadratic powers on their full real split domain -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- Keep the printed scale factor at every order where the split is defined. -/
def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit : CalculusRule := { rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting with
  id := "integration.rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):3"
  offCutComplex := []
  conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.int 0)),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "a") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.or (.nint (.var "p")) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))
      (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.app2 .add (.var "A") (.app2 .mul (.var "B") (.var "x"))) (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))))), (.int 0)]) (.args [])))] }

noncomputable def rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit_holds_real : rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.heads, Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.heads]) _ rfl
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives
    (restrictedIntegrandHasValueAndPowers_real E rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.conditions rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.body [] [] (by simp)) _ (by rfl) (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  have hdom := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF
  have hList := hc
  simp only [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit, AllConditionsHold, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    and_true] at hList
  have hs := hList.2.2.2.2.2.2.2
  simp only [ConditionHolds, ConditionHoldsWithPowers, evalWithPowers, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers,
    TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation] at hs
  have hs' : (∃ j : ℤ, (E.fn "k" [env "p"]) = j) ∨ (¬ (∃ j : ℤ, env "p" = j)) ∨ 0 < env "d" + env "e" * x + env "f" * x ^ 2 := by
    rcases hs with hi | hn | ha
    · exact .inl (by simpa only [intValue?_eq_some_iff] using hi.2)
    · exact .inr (.inl (by simpa only [intValue?_eq_some_iff, not_exists] using hn.2))
    · obtain ⟨v, hv, he⟩ := (hA _ _).1 ha.2.2 x (by
      simp [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting, DefinedWithPowers, evalWithPowers, L.pow.pow_two, FieldInterpretation.withHeadInterpretation] at hdom ⊢
      tauto) trivial
      have he' : env "d" + env "e" * x + env "f" * x ^ 2 = v := by simpa [evalWithPowers, L.pow.pow_two] using he
      exact .inr (.inr (he'.symm ▸ hv))
  have hck := hList.1
  have hbalance₁ := hList.2.1
  have hbalance₂ := hList.2.2.1
  have hp := hList.2.2.2.1
  have hscale := hList.2.2.2.2.1
  have hka := hList.2.2.2.2.2.1
  have hkd := hList.2.2.2.2.2.2.1
  clear hc hList hs
  simp only [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit] at hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting] at hck hbalance₁ hbalance₂ hp hscale hka hkd
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, true_and] at hck
  change (E.fnDefined "k" [env "p"] ∧ ∃ j : ℤ, E.fn "k" [env "p"] = j) ∨ 0 < env "a" at hka
  change (E.fnDefined "k" [env "p"] ∧ ∃ j : ℤ, E.fn "k" [env "p"] = j) ∨ 0 < env "d" at hkd
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "A" = A, env "B" = B, env "C" = C, env "p" = p, env "q" = q at *
  change E.fnDefined "k" [p] at hck
  have hFn : I.ext.fn "k" [p] = E.fn "k" [p] := rfl
  rw [hFn] at ⊢
  generalize hK : E.fn "k" [p] = K at *
  let U := a + b * x + c * x ^ 2
  let W := d + e * x + f * x ^ 2
  have kd : d ≠ 0 := hscale.1
  have e0 : U = a * d⁻¹ * W := by
    dsimp [U, W]; field_simp; linear_combination x * hbalance₂ + x^2 * hbalance₁
  have h1 : P.powDefined U p := by dsimp [U]; grind
  have u0 := L.pow.ne_zero _ _ h1
  have v0 : W ≠ 0 := fun hv => u0 (by rw [e0, hv, mul_zero])
  have hconstants : (∃ j : ℤ, K = j) ∨ 0 < a ∧ 0 < d := by
    by_cases hj : ∃ j : ℤ, K = j
    · exact .inl hj
    · exact .inr ⟨hka.resolve_left (fun h => hj h.2), hkd.resolve_left (fun h => hj h.2)⟩
  have hchart : 0 < a * d⁻¹ ∧ 0 < W ∨ (∃ i : ℤ, p = i) ∧ (∃ j : ℤ, K = j) := by
    by_cases hi : ∃ i : ℤ, p = i
    · by_cases hj : ∃ j : ℤ, K = j
      · exact .inr ⟨hi, hj⟩
      · exact .inl ⟨mul_pos ((hconstants.resolve_left hj).1) (inv_pos.mpr (hconstants.resolve_left hj).2), (hs'.resolve_left hj).resolve_left (fun h => h hi)⟩
    · have hcpos : 0 < a * d⁻¹ := (hp.resolve_left hi).2
      have hu : 0 < U := h1.resolve_right (fun h => hi h.2)
      exact .inl ⟨hcpos, pos_of_mul_pos_right (e0 ▸ hu) hcpos.le⟩
  have hu : PowerExtension.real.powDefined (a * d⁻¹ * W) p := e0 ▸ h1
  obtain ⟨d1, d2, d3, d4, d5, h5, h6⟩ := real_scale_split_of_positive_or_integral hchart hu
  rw [← e0] at d3 h5 h6
  have ka : a ≠ 0 := fun h => hscale.2 (by rw [h, zero_mul])
  obtain ⟨ad, dd, dn, hquot⟩ := real_scale_quotient ka kd hconstants
  change P.powDefined W p at d1
  change P.powDefined a K at ad
  change P.powDefined d K at dd
  change P.pow d K ≠ 0 at dn
  rw [sub_eq_add_neg] at d3 d4 d5 h5
  change P.powDefined U (p + -K) at d3
  change P.powDefined W (p + -K) at d4
  have du : P.powDefined U (p + -1 * K) := by simpa only [neg_mul, one_mul] using d3
  have dv : P.powDefined W (p + -1 * K) := by simpa only [neg_mul, one_mul] using d4
  have nv : P.pow W (p + -1 * K) ≠ 0 := L.alg.ne_zero _ _ dv
  have hdv : d ^ K ≠ 0 := dn
  have hkDef : (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "k" [p] := hck
  have h5' : P.pow a K * P.pow U (p + -1 * K) * (P.pow d K)⁻¹ * (P.pow W (p + -1 * K))⁻¹ * P.pow W p = P.pow U p := by
    change a ^ K * U ^ (p + -1 * K) * (d ^ K)⁻¹ * (W ^ (p + -1 * K))⁻¹ * W ^ p = U ^ p
    simp only [neg_mul, one_mul]
    rw [show a ^ K * U ^ (p + -K) * (d ^ K)⁻¹ = (a ^ K * (d ^ K)⁻¹) * U ^ (p + -K) by ring, hquot, h5, h6]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  dsimp [U, W] at d1 d2 d3 d4 d5 h5 h5'
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      (((A + (B * x)) + (C * (x) ^ 2))) * h5'

/-- Keep the printed scale factor at every order where the split is defined. -/
def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit : CalculusRule := { rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting with
  id := "integration.rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit"
  legacyId := some "rubi:1 Algebraic functions/1.2 Trinomial products/1.2.1 Quadratic/1.2.1.7 (a+b x+c x^2)^p (d+e x+f x^2)^q (A+B x+C x^2):4"
  offCutComplex := []
  conditions := [.defined (.fn "k" (.args [(.var "p")])),
    .eq (.app2 .add (.app2 .mul (.var "c") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "f"))) (.int 0),
    .eq (.app2 .add (.app2 .mul (.var "b") (.var "d")) (.app2 .mul (.app2 .mul (.int (-1)) (.var "a")) (.var "e"))) (.int 0),
    .or (.int (.var "p")) (.gt (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.int 0)),
    .ne (.app2 .mul (.var "a") (.pow (.var "d") (.int (-1)))) (.int 0),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "a") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.gt (.var "d") (.int 0)),
    .or (.int (.fn "k" (.args [(.var "p")]))) (.or (.nint (.var "p")) (.pred ⟨"osr1", "above"⟩ "x" (.args [(.app2 .add (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2))))
      (.app2 .mul (.int 0) (.app2 .mul (.app2 .mul (.pow (.app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "c") (.pow (.var "x") (.int 2)))) (.var "p")) (.pow (.app2 .add (.app2 .add (.var "d") (.app2 .mul (.var "e") (.var "x"))) (.app2 .mul (.var "f") (.pow (.var "x") (.int 2)))) (.var "q"))) (.app2 .add (.var "A") (.app2 .mul (.var "C") (.pow (.var "x") (.int 2))))))), (.int 0)]) (.args [])))] }

noncomputable def rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.heads : List HeadSemantics := [Heads.differByPositiveReal]

theorem rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit_holds_real : rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.HoldsForAllExponentsWithHeads rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.heads, Heads.differByPositiveReal], fun E hE => ?_⟩
  have hA := hE Heads.differByPositiveReal (by simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.heads]) _ rfl
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  have L := InterpretationLaws.realWithHeads E
  refine L.rewriting_holds_of_equal_logarithmic_derivatives
    (restrictedIntegrandHasValueAndPowers_real E rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.conditions rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.body [] [] (by simp)) _ (by rfl) (by decide) fun env hc x hN _ => ?_
  have hF := hN.self_of_nhds
  have hdom := (L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.2 hF
  have hList := hc
  simp only [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit, AllConditionsHold, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    and_true] at hList
  have hs := hList.2.2.2.2.2.2.2
  simp only [ConditionHolds, ConditionHoldsWithPowers, evalWithPowers, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers,
    TermIsDefined, exprValue, FieldInterpretation.withHeadInterpretation] at hs
  have hs' : (∃ j : ℤ, (E.fn "k" [env "p"]) = j) ∨ (¬ (∃ j : ℤ, env "p" = j)) ∨ 0 < env "d" + env "e" * x + env "f" * x ^ 2 := by
    rcases hs with hi | hn | ha
    · exact .inl (by simpa only [intValue?_eq_some_iff] using hi.2)
    · exact .inr (.inl (by simpa only [intValue?_eq_some_iff, not_exists] using hn.2))
    · obtain ⟨v, hv, he⟩ := (hA _ _).1 ha.2.2 x (by
      simp [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting, DefinedWithPowers, evalWithPowers, L.pow.pow_two, FieldInterpretation.withHeadInterpretation] at hdom ⊢
      tauto) trivial
      have he' : env "d" + env "e" * x + env "f" * x ^ 2 = v := by simpa [evalWithPowers, L.pow.pow_two] using he
      exact .inr (.inr (he'.symm ▸ hv))
  have hck := hList.1
  have hbalance₁ := hList.2.1
  have hbalance₂ := hList.2.2.1
  have hp := hList.2.2.2.1
  have hscale := hList.2.2.2.2.1
  have hka := hList.2.2.2.2.2.1
  have hkd := hList.2.2.2.2.2.2.1
  clear hc hList hs
  simp only [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit] at hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hF ⊢
  slope_values [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting] at hck hbalance₁ hbalance₂ hp hscale hka hkd
  simp only [ConditionHoldsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, evalWithPowers, true_and] at hck
  change (E.fnDefined "k" [env "p"] ∧ ∃ j : ℤ, E.fn "k" [env "p"] = j) ∨ 0 < env "a" at hka
  change (E.fnDefined "k" [env "p"] ∧ ∃ j : ℤ, E.fn "k" [env "p"] = j) ∨ 0 < env "d" at hkd
  generalize env "a" = a, env "b" = b, env "c" = c, env "d" = d, env "e" = e, env "f" = f,
    env "A" = A, env "C" = C, env "p" = p, env "q" = q at *
  change E.fnDefined "k" [p] at hck
  have hFn : I.ext.fn "k" [p] = E.fn "k" [p] := rfl
  rw [hFn] at ⊢
  generalize hK : E.fn "k" [p] = K at *
  let U := a + b * x + c * x ^ 2
  let W := d + e * x + f * x ^ 2
  have kd : d ≠ 0 := hscale.1
  have e0 : U = a * d⁻¹ * W := by
    dsimp [U, W]; field_simp; linear_combination x * hbalance₂ + x^2 * hbalance₁
  have h1 : P.powDefined U p := by dsimp [U]; grind
  have u0 := L.pow.ne_zero _ _ h1
  have v0 : W ≠ 0 := fun hv => u0 (by rw [e0, hv, mul_zero])
  have hconstants : (∃ j : ℤ, K = j) ∨ 0 < a ∧ 0 < d := by
    by_cases hj : ∃ j : ℤ, K = j
    · exact .inl hj
    · exact .inr ⟨hka.resolve_left (fun h => hj h.2), hkd.resolve_left (fun h => hj h.2)⟩
  have hchart : 0 < a * d⁻¹ ∧ 0 < W ∨ (∃ i : ℤ, p = i) ∧ (∃ j : ℤ, K = j) := by
    by_cases hi : ∃ i : ℤ, p = i
    · by_cases hj : ∃ j : ℤ, K = j
      · exact .inr ⟨hi, hj⟩
      · exact .inl ⟨mul_pos ((hconstants.resolve_left hj).1) (inv_pos.mpr (hconstants.resolve_left hj).2), (hs'.resolve_left hj).resolve_left (fun h => h hi)⟩
    · have hcpos : 0 < a * d⁻¹ := (hp.resolve_left hi).2
      have hu : 0 < U := h1.resolve_right (fun h => hi h.2)
      exact .inl ⟨hcpos, pos_of_mul_pos_right (e0 ▸ hu) hcpos.le⟩
  have hu : PowerExtension.real.powDefined (a * d⁻¹ * W) p := e0 ▸ h1
  obtain ⟨d1, d2, d3, d4, d5, h5, h6⟩ := real_scale_split_of_positive_or_integral hchart hu
  rw [← e0] at d3 h5 h6
  have ka : a ≠ 0 := fun h => hscale.2 (by rw [h, zero_mul])
  obtain ⟨ad, dd, dn, hquot⟩ := real_scale_quotient ka kd hconstants
  change P.powDefined W p at d1
  change P.powDefined a K at ad
  change P.powDefined d K at dd
  change P.pow d K ≠ 0 at dn
  rw [sub_eq_add_neg] at d3 d4 d5 h5
  change P.powDefined U (p + -K) at d3
  change P.powDefined W (p + -K) at d4
  have du : P.powDefined U (p + -1 * K) := by simpa only [neg_mul, one_mul] using d3
  have dv : P.powDefined W (p + -1 * K) := by simpa only [neg_mul, one_mul] using d4
  have nv : P.pow W (p + -1 * K) ≠ 0 := L.alg.ne_zero _ _ dv
  have hdv : d ^ K ≠ 0 := dn
  have hkDef : (FieldInterpretation.real.withHeadInterpretation E).ext.fnDefined "k" [p] := hck
  have h5' : P.pow a K * P.pow U (p + -1 * K) * (P.pow d K)⁻¹ * (P.pow W (p + -1 * K))⁻¹ * P.pow W p = P.pow U p := by
    change a ^ K * U ^ (p + -1 * K) * (d ^ K)⁻¹ * (W ^ (p + -1 * K))⁻¹ * W ^ p = U ^ p
    simp only [neg_mul, one_mul]
    rw [show a ^ K * U ^ (p + -K) * (d ^ K)⁻¹ = (a ^ K * (d ^ K)⁻¹) * U ^ (p + -K) by ring, hquot, h5, h6]
  have l := logarithmic_derivative_eq_of_proportional (u' := ((b * 1) + (c * (2 * x ^ 1 * 1))))
      (v' := ((e * 1) + (f * (2 * x ^ 1 * 1)))) u0 v0 e0 (by
    first | grind | (field_simp; ring1) | (field_simp; grind) | (field_simp; done))
  dsimp [U, W] at d1 d2 d3 d4 d5 h5 h5'
  obtain ⟨g0, g0'⟩ := L.alg.add (((d + (e * x)) + (f * (x) ^ 2))) (p) (q) (by grind) (by grind)
  refine ⟨by grind, by grind, ?_, ?_⟩
  · first | ring1 | linear_combination (p + -1 * K) * l
  · rw [g0']; linear_combination (P.pow (((d + (e * x)) + (f * (x) ^ 2))) (q)) *
      ((A + (C * (x) ^ 2))) * h5'

/-- The fractional split order `1/3` is admitted on positive proportional quadratics. -/
example :
    let env : String → ℝ := fun n => if n = "p" ∨ n = "q" then 1/2 else
      if n = "a" ∨ n = "b" ∨ n = "c" then 2 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun s _ => if s = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.conditions ∧ TermIsDefined I P env rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit.body := by
  have hhalf : ∀ j : ℤ, (1/2 : ℝ) ≠ j := by
    intro j hj
    have h : (1 : ℤ) = 2*j := by exact_mod_cast (show (1 : ℝ) = 2 * (j : ℝ) by linarith)
    omega
  norm_num [rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewritingWithDefinedScaleSplit, rubi01_02_01_07Version4_16Rule003TwoQuadraticPowersTimesQuadraticRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, hhalf]

/-- The fractional split order `1/3` is admitted on positive proportional quadratics. -/
example :
    let env : String → ℝ := fun n => if n = "p" ∨ n = "q" then 1/2 else
      if n = "a" ∨ n = "b" ∨ n = "c" then 2 else 1
    let E : HeadInterpretation ℝ := { HeadInterpretation.none with
      fn := fun s _ => if s = "k" then 1/3 else 1, fnDefined := fun _ _ => True }
    let I := FieldInterpretation.real.withHeadInterpretation E
    let P := PowerExtension.realWithHeads E
    AllConditionsHold I P env rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.conditions ∧ TermIsDefined I P env rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit.body := by
  have hhalf : ∀ j : ℤ, (1/2 : ℝ) ≠ j := by
    intro j hj
    have h : (1 : ℤ) = 2*j := by exact_mod_cast (show (1 : ℝ) = 2 * (j : ℝ) by linarith)
    omega
  norm_num [rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewritingWithDefinedScaleSplit, rubi01_02_01_07Version4_16Rule004TwoQuadraticPowersTimesQuadraticBinomialRewriting, AllConditionsHold, ConditionHolds, ConditionHoldsWithPowers,
    TermIsDefined, exprValue, evalWithPowers, DefinedWithPowers, evalArgumentsWithPowers,
    DefinedArgumentsWithPowers, FieldInterpretation.withHeadInterpretation, FieldInterpretation.real,
    PowerExtension.realWithHeads, intValue?_eq_some_iff, hhalf]

end OSR.Rubi

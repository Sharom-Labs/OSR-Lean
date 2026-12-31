module

public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicRules
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicSubstitution
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.RubiExtension.Trinomials.WrittenConic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def unweightedConditions : List Condition := [.int p, .int shifted]

def literalQuartic (v : Expr) : Expr := add (.var "a") (mul (.var "c") (.pow v (.int 4)))

def unweightedIntegrandFor (literal : Bool) (v exponent : Expr) : Expr :=
  if literal then mul (.pow (binomial v) exponent) (.pow (literalQuartic v) p)
  else unweightedIntegrand v exponent

def unweightedRuleFor (literal : Bool) (suffix : String) (cs : List Condition) (g H : Expr) : CalculusRule where
  id := "integration.rubiExtension01_02_02_03Conic" ++ suffix
  shape := .antiderivSubst
  x := "x"
  body := unweightedIntegrandFor literal x q
  result := .var "I1"
  independent := if literal then ["a", "c", "d", "e", "p", "q"] else ["a", "b", "c", "d", "e", "p", "q"]
  conditions := unweightedConditions ++ cs
  integrals := [("I1", H)]
  substs := [("I1", g)]
  priority := 100000
  description := "Rationalize the sole quadratic radical by an Euler substitution"
  provenance := ⟨.derived, []⟩

abbrev unweightedRule (suffix : String) (cs : List Condition) (g H : Expr) : CalculusRule :=
  unweightedRuleFor false suffix cs g H

def unweightedFiniteRealRuleFor (literal : Bool) : CalculusRule :=
  unweightedRuleFor literal (if literal then "LiteralFiniteReal" else "FiniteReal")
    [.gt d (.int 0), .ne e (.int 0)]
    finiteZ (div (mul (.int 2) (unweightedIntegrandFor literal finiteX shifted)) (sub e (sq x)))

def unweightedInfinityRealRuleFor (literal : Bool) : CalculusRule :=
  unweightedRuleFor literal (if literal then "LiteralInfinityReal" else "InfinityReal")
    [.ne d (.int 0), .gt e (.int 0)]
    infinityZ (div (unweightedIntegrandFor literal infinityX shifted) (mul (root e) x))

abbrev unweightedFiniteRealRule := unweightedFiniteRealRuleFor false
abbrev literalFiniteRealRule := unweightedFiniteRealRuleFor true
abbrev unweightedInfinityRealRule := unweightedInfinityRealRuleFor false
abbrev literalInfinityRealRule := unweightedInfinityRealRuleFor true

def unweightedInfinityComplexRuleFor (literal : Bool) : CalculusRule :=
  unweightedRuleFor literal (if literal then "LiteralInfinityComplex" else "InfinityComplex")
    [.ne d (.int 0), .ne e (.int 0)] infinityZ
    (div (unweightedIntegrandFor literal infinityX shifted) (mul (root e) x))

abbrev unweightedInfinityComplexRule := unweightedInfinityComplexRuleFor false
abbrev literalInfinityComplexRule := unweightedInfinityComplexRuleFor true

section Generic
variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem unweighted_infinity_holds (literal : Bool) (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I)
    {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold I P env cs → env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "e") 2) :
    SubstitutionHoldsForAllExponents I P "x" (unweightedConditions ++ cs) (unweightedIntegrandFor literal x q) (.var "I1")
      [("I1", div (unweightedIntegrandFor literal infinityX shifted) (mul (root e) x))] [("I1", infinityZ)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [unweightedConditions, List.cons_append, List.nil_append, AllConditionsHold] at hc
  have hg := hcs env hc.2.2
  have hc' : AllConditionsHold I P env unweightedConditions := ⟨hc.1, hc.2.1, trivial⟩
  simp only [unweightedConditions, p, shifted, q, add, div, mul] at hc'
  read_rule at hc'
  obtain ⟨-, hj⟩ := hc'
  rcases hj with ⟨j, hj⟩
  obtain ⟨hd, he, hρd⟩ := hg
  cases literal <;> simp only [infinityZ, infinityX, unweightedIntegrandFor, unweightedIntegrand,
    literalQuartic, ite_true, ite_false, Bool.false_eq_true, binomial, quartic, shifted, add, sub, mul,
    div, d, e, x, p, q, root, sq] <;> read_rule
  all_goals
    let Y := fun v : K => I.root (env "d" + env "e" * v ^ 2) 2
    let ρ := I.root (env "e") 2
    let z := fun v => Conic.infinity ρ v (Y v)
    have hρ : ρ ^ 2 = env "e" := L.root_sq _ hρd
    have hρ₀ : ρ ≠ 0 := L.root_ne_zero hρd he
    refine ⟨1, z, fun v => by simp [z, Conic.infinity, add_comm, Y, ρ], fun t hF => ?_⟩
    have hD := hF.mono fun _ hv => hv.1
    have hj' : env "q" + (2 : K)⁻¹ = j := by simpa [L.pow.pow_neg_one] using hj
    obtain ⟨hySq, hy₀, hy', hYr, hN, hPow⟩ := root_data L Q hd he j hj' hD
    have hz₀ := Conic.infinity_regular hd hρ hySq
    have hInv := Conic.infinity_inverse hd hρ₀ hρ hySq
    have hs := Conic.infinity_strict_deriv (Y := Y) hρ hy₀ hy'
    change z t ≠ 0 at hz₀
    change Y t ≠ 0 at hy₀
    have hInv' : (z t + -1 * (env "d" * (z t)⁻¹)) * (2 * I.root (env "e") 2)⁻¹ = t := by
      change Conic.infinityInverse (env "d") ρ (z t) = t at hInv
      simpa only [Conic.infinityInverse, div_eq_mul_inv, sub_eq_add_neg, neg_one_mul, ρ] using hInv
    refine ⟨ρ * z t / Y t, ⟨hYr, hρd⟩, hs,
      div_ne_zero (mul_ne_zero hρ₀ hz₀) hy₀, ?_, ?_, fun a => by simp⟩
    · rw [hInv']
      have hF' := hF.self_of_nhds
      simp [hz₀, hρd, hρ₀, hF'.2, hN, show I.root (env "e") 2 = ρ from rfl]
    · rw [hInv']
      simp only [one_mul, hPow, show I.root (env "e") 2 = ρ from rfl]
      rw [show I.root (env "d" + env "e" * t ^ 2) 2 = Y t from rfl]
      field_simp [hρ₀, hz₀, hy₀]

private theorem unweighted_finite_holds (literal : Bool) (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I)
    {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold I P env cs → env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "d") 2 ∧
      ∀ u, I.rootDefined u 2 → I.root u 2 + I.root (env "d") 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" (unweightedConditions ++ cs) (unweightedIntegrandFor literal x q) (.var "I1")
      [("I1", div (mul (.int 2) (unweightedIntegrandFor literal finiteX shifted)) (sub e (sq x)))] [("I1", finiteZ)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [unweightedConditions, List.cons_append, List.nil_append, AllConditionsHold] at hc
  obtain ⟨hd, he, hbD, hb⟩ := hcs env hc.2.2
  have hc' : AllConditionsHold I P env unweightedConditions := ⟨hc.1, hc.2.1, trivial⟩
  simp only [unweightedConditions, p, shifted, q, add, div, mul] at hc'
  read_rule at hc'
  obtain ⟨-, ⟨j, hj⟩⟩ := hc'
  cases literal <;> simp only [finiteZ, finiteX, unweightedIntegrandFor, unweightedIntegrand,
    literalQuartic, ite_true, ite_false, Bool.false_eq_true, binomial, quartic, shifted, add, sub, mul,
    div, d, e, x, p, q, root, sq] <;> read_rule
  all_goals
    let Y := fun v : K => I.root (env "d" + env "e" * v ^ 2) 2
    let b := I.root (env "d") 2
    let z := fun v => Conic.finite (env "e") 0 b v (Y v)
    have hbSq : b ^ 2 = env "d" + env "e" * 0 ^ 2 := by simpa using L.root_sq _ hbD
    refine ⟨1, z, fun v => by simp [z, Conic.finite, div_eq_mul_inv, Y, b], fun t hF => ?_⟩
    have hD := hF.mono fun _ hv => hv.1
    have hj' : env "q" + (2 : K)⁻¹ = j := by simpa using hj
    obtain ⟨hySq, hy₀, hy', hYr, hN, hPow⟩ := root_data L Q hd he j hj' hD
    have hsum : Y t + b ≠ 0 := hb _ hYr
    have hz₀ : env "e" - (z t) ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm (Conic.finite_regular hd he hbSq hySq hsum))
    have hInv : Conic.finiteInverse (env "e") 0 b (z t) = t := Conic.finite_inverse hd he hbSq hySq hsum
    have hs := Conic.finite_strict_deriv (Y := Y) hbSq hySq hsum hy₀ hy'
    have hInv' : 2 * I.root (env "d") 2 * z t * (env "e" + -1 * (z t) ^ 2)⁻¹ = t := by
      convert hInv using 1
      simp only [Conic.finiteInverse, mul_zero, zero_sub, zero_add, neg_one_mul, ← sub_eq_add_neg, div_eq_mul_inv]
      rw [show env "e" - (z t) ^ 2 = -((z t) ^ 2 - env "e") by ring, inv_neg]
      ring
    refine ⟨(env "e" - (z t) ^ 2) / (2 * Y t), ⟨⟨hYr, hbD⟩, hsum⟩, hs,
      div_ne_zero hz₀ (mul_ne_zero two_ne_zero hy₀), ?_, ?_, fun a => by simp⟩
    · rw [hInv']
      have hF' := hF.self_of_nhds
      simp [hbD, hz₀, hF'.2, hN, ← sub_eq_add_neg]
    · rw [hInv']
      simp only [one_mul, hPow, show I.root (env "d" + env "e" * t ^ 2) 2 = Y t from rfl,
        neg_one_mul, ← sub_eq_add_neg]
      change Y t ≠ 0 at hy₀
      field_simp [hz₀, hy₀]

end Generic

theorem unweightedInfinityRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] unweightedInfinityRealRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine unweighted_infinity_holds false (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.ne d (.int 0), .gt e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  exact ⟨hc.1, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).2,
    ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).1⟩

theorem unweightedFiniteRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] unweightedFiniteRealRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine unweighted_finite_holds false (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.gt d (.int 0), .ne e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  have hd : 0 < env "d" := hc.1
  exact ⟨hd.ne', hc.2, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.1).1,
    fun u _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.2 hd)).ne'⟩


theorem literalInfinityRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] literalInfinityRealRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine unweighted_infinity_holds true (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.ne d (.int 0), .gt e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  exact ⟨hc.1, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).2,
    ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).1⟩

theorem literalFiniteRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] literalFiniteRealRule .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine unweighted_finite_holds true (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.gt d (.int 0), .ne e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  have hd : 0 < env "d" := hc.1
  exact ⟨hd.ne', hc.2, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.1).1,
    fun u _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.2 hd)).ne'⟩


private noncomputable abbrev complexField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private noncomputable abbrev complexPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
private abbrev DomainC (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (complexField E) (complexPowers E) PrincipalDomain.complex ["x", "I1"]

private theorem complex_root_coefficient (E : HeadInterpretation ℂ) (u : ℂ) : (complexField E).root u 2 ^ 2 = u :=
  complex_sqrt_sq u

private theorem unweighted_body_complex_domain (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) :
    DomainC E (Function.update env "x" v) (unweightedIntegrandFor literal x q) ↔
      (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q") ∧
      (complexPowers E).powDefined ((if literal then env "a" else env "a" + env "b" * v ^ 2) + env "c" * v ^ 4) (env "p") := by
  have L := InterpretationLaws.complexWithHeads E
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  cases literal <;> simp (config := { decide := true }) [unweightedIntegrandFor, unweightedIntegrand, literalQuartic, binomial, quartic, x, add, mul,
    d, e, p, q, sq, DomainC, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
    L.pow.pow_two, h4]

theorem unweighted_infinity_rule_holds_complex (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (unweightedInfinityComplexRuleFor literal) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, unweightedInfinityComplexRuleFor,
    unweightedRuleFor, ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    List.map_cons, List.map_nil, Prod.fst]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  let Y := fun v : ℂ => (complexField E).root (env "d" + env "e" * v ^ 2) 2
  let ρ := (complexField E).root (env "e") 2
  let z := fun v => Conic.infinity ρ v (Y v)
  have hd : env "d" ≠ 0 := by
    simpa [d, evalWithPowers] using (hc (.ne d (.int 0)) (by simp [unweightedConditions])).2.2
  have he : env "e" ≠ 0 := by
    simpa [e, evalWithPowers] using (hc (.ne e (.int 0)) (by simp [unweightedConditions])).2.2
  have hρ : ρ ^ 2 = env "e" := complex_root_coefficient E _
  have hρ₀ : ρ ≠ 0 := fun h => he (by rw [← hρ, h, zero_pow (by decide)])
  have hj₀ := (hc (.int shifted) (by simp [unweightedConditions])).2
  obtain ⟨j, hj₀⟩ := hj₀
  have hj : env "q" + (2 : ℂ)⁻¹ = j := by
    apply ((complexField E).toInt?_eq _ _).1 at hj₀
    simpa [shifted, add, div, mul, q, evalWithPowers, L.pow.pow_neg_one] using hj₀
  have hF' := hF.mono fun v h => (unweighted_body_complex_domain literal E env v).1 h
  have data (s : ℂ) (hs : ∀ᶠ v in 𝓝 s, (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q")) :=
    root_data L (QuadraticRadicandNonzeroLaw.complexWithHeads E) hd he j hj hs
  have hd' := hF'.mono fun _ h => h.1
  obtain ⟨hySq, hy₀, hy', hYr, hN, hPow⟩ := data t hd'
  have hz₀ := Conic.infinity_regular hd hρ hySq
  have hzD := Conic.infinity_strict_deriv (Y := Y) hρ hy₀ hy'
  have hZval (v : ℂ) : substitutedValueAtWithPowers (complexField E) (complexPowers E) env [("I1", infinityZ)] "x" "I1" v = z v := by
    simp [substitutedValueAtWithPowers, infinityZ, binomial, x, d, e, root, add, mul, sq, evalWithPowers,
      L.pow.pow_two, z, Conic.infinity, ρ, Y]
  let H := div (unweightedIntegrandFor literal infinityX shifted) (mul (root e) x)
  let W := fun v : ℂ => (complexPowers E).pow ((if literal then env "a" else env "a" + env "b" * v ^ 2) + env "c" * v ^ 4) (env "p")
  let N := fun v : ℂ => (complexPowers E).pow (env "d" + env "e" * v ^ 2) (env "q" + (2 : ℂ)⁻¹)
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  have hDin (v : ℂ) (hv : (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q")) :
      DomainC E (Function.update env "x" v) infinityZ := by
    have hr := L.root_of_half _ _ j hv hj
    simp (config := { decide := true }) [DomainC, infinityZ, binomial, x, d, e, root, add, mul, sq, evalWithPowers,
      L.pow.pow_two, HasValueOffCuts, Expr.variesWith, Expr.varList, PrincipalDomain.complex,
      (complexField E).toInt?_eq, intValue?_eq_some_iff, hr]
  have hHnear : ∀ᶠ v in 𝓝 t, DomainC E (Function.update env "x" (z v)) H := by
    filter_upwards [hF', hd'.eventually_nhds] with v hv hv'
    obtain ⟨hYv, -, -, -, hvN, -⟩ := data v hv'
    have hZv : z v ≠ 0 := Conic.infinity_regular hd hρ hYv
    have hX := Conic.infinity_inverse hd hρ₀ hρ hYv
    have hX' : (z v - env "d" / z v) / (2 * ρ) = v := hX
    cases literal <;> simp (config := { decide := true }) [H, DomainC, infinityX,
      unweightedIntegrandFor, literalQuartic, unweightedIntegrand, binomial, quartic, x, d, e, p, shifted, q,
      root, add, mul, div, sub, sq, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
      evalWithPowers, L.pow.pow_two, h4, L.pow.pow_neg_one, PrincipalDomain.complex, intValue?_eq_some_iff,
      hZv, show (complexField E).root (env "e") 2 = ρ from rfl, hρ₀, ← sub_eq_add_neg, ← div_eq_mul_inv,
      -mul_inv_rev, -inv_div, hX', hvN] <;> simpa using hv.2
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl : i = ("I1", H) := by simpa using hi
    refine ⟨hd'.mono (fun v hv g hg => ?_), ?_⟩
    · obtain rfl : infinityZ = g := by simpa using hg
      exact hDin v hv
    · rw [hZval, ← hzD.map_nhds_eq (div_ne_zero (mul_ne_zero hρ₀ hz₀) hy₀)]
      exact hHnear
  · intro Φ hΦ
    refine ⟨Filter.Eventually.of_forall fun _ => trivial, ?_⟩
    have hΦ' := hΦ ("I1", H) (by simp [H])
    simp only [Prod.fst, Prod.snd, hZval] at hΦ'
    have hX' : (z t - env "d" / z t) / (2 * ρ) = t := Conic.infinity_inverse hd hρ₀ hρ hySq
    have hEval : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" (z t)) H =
        (N t * W t) / (ρ * z t) := by
      cases literal <;> simp [H, N, W, infinityX, unweightedIntegrandFor, literalQuartic, unweightedIntegrand, binomial, quartic, x, d, e, p, shifted, q, root, add, mul, div, sub,
        sq, evalWithPowers, L.pow.pow_two, h4, L.pow.pow_neg_one, ← sub_eq_add_neg, ← div_eq_mul_inv,
        -mul_inv_rev, -inv_div, show (complexField E).root (env "e") 2 = ρ from rfl, hX']
    rw [hEval] at hΦ'
    have hComp := hΦ'.comp t hzD.hasDerivAt
    have htval : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" t) (unweightedIntegrandFor literal x q) =
        (N t / Y t) * W t := by
      cases literal <;>
      simp only [unweightedIntegrandFor, literalQuartic, unweightedIntegrand, binomial, quartic, N, W, x, d, e, p, q, add, mul, sq, evalWithPowers,
        Function.update_self, Function.update_of_ne, String.reduceEq, not_false_eq_true,
        Int.cast_ofNat, L.pow.pow_two, h4, ite_true, ite_false, Bool.false_eq_true] <;>
      simp (config := { decide := true }) only [Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true] <;>
      rw [hPow]
    rw [htval]
    refine (hComp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · change Y t ≠ 0 at hy₀
      change z t ≠ 0 at hz₀
      change N t * W t / (ρ * z t) * (ρ * z t / Y t) = _
      field_simp [hz₀, hy₀, hρ₀]
    · simp [Function.comp_apply, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hZval]

theorem unweightedInfinityComplexRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] unweightedInfinityComplexRule .complex :=
  unweighted_infinity_rule_holds_complex false

theorem literalInfinityComplexRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalInfinityComplexRule .complex :=
  unweighted_infinity_rule_holds_complex true

end OSR.RubiExtension.Trinomials.WrittenConic

module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Toolkit.ReductionFormula

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicSubstitution
import OSR.Toolkit.EulerSubstitutions
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.RootQuotient
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

namespace OSR.RubiExtension.Trinomials.WrittenConic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

def add (a b : Expr) : Expr := .app2 .add a b
def mul (a b : Expr) : Expr := .app2 .mul a b
def div (a b : Expr) : Expr := mul a (.pow b (.int (-1)))
def sub (a b : Expr) : Expr := add a (mul (.int (-1)) b)
def sq (a : Expr) : Expr := .pow a (.int 2)
def root (a : Expr) : Expr := .app2 .root a (.int 2)
def x : Expr := .var "x"
def d : Expr := .var "d"
def e : Expr := .var "e"
def m : Expr := .var "m"
def p : Expr := .var "p"
def q : Expr := .var "q"
def shifted : Expr := add q (div (.int 1) (.int 2))
def binomial (v : Expr) : Expr := add d (mul e (sq v))
def quartic (v : Expr) : Expr := add (add (.var "a") (mul (.var "b") (sq v))) (mul (.var "c") (.pow v (.int 4)))
def integrand (v exponent : Expr) : Expr := mul (mul (.pow (mul (.var "f") v) m) (.pow (binomial v) exponent)) (.pow (quartic v) p)
def literalQuartic (v : Expr) : Expr := add (.var "a") (mul (.var "c") (.pow v (.int 4)))

def integrandFor (literal : Bool) (v exponent : Expr) : Expr :=
  if literal then mul (mul (.pow (mul (.var "f") v) m) (.pow (binomial v) exponent)) (.pow (literalQuartic v) p)
  else integrand v exponent

def unweightedIntegrand (v exponent : Expr) : Expr := mul (.pow (binomial v) exponent) (.pow (quartic v) p)
def unweightedIntegrandFor (literal : Bool) (v exponent : Expr) : Expr :=
  if literal then mul (.pow (binomial v) exponent) (.pow (literalQuartic v) p)
  else unweightedIntegrand v exponent

def finiteZ : Expr := div (mul e x) (add (root (binomial x)) (root d))
def finiteX : Expr := div (mul (mul (.int 2) (root d)) x) (sub e (sq x))
def infinityZ : Expr := add (root (binomial x)) (mul (root e) x)
def infinityX : Expr := div (sub x (div d x)) (mul (.int 2) (root e))

def conditions : List Condition := [.int m, .int p, .int shifted]

def ruleFor (literal : Bool) (suffix : String) (cs : List Condition) (g H : Expr) : CalculusRule where
  id := "integration.rubiExtension01_02_02_04Conic" ++ suffix
  shape := .antiderivSubst
  x := "x"
  body := integrandFor literal x q
  result := .var "I1"
  independent := if literal then ["a", "c", "d", "e", "f", "m", "p", "q"] else ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := conditions ++ cs
  integrals := [("I1", H)]
  substs := [("I1", g)]
  priority := 100000
  description := "Rationalize the sole quadratic radical by an Euler substitution"
  provenance := ⟨.derived, []⟩

abbrev rule := ruleFor false

def finiteRealRuleFor (literal : Bool) : CalculusRule :=
  ruleFor literal (if literal then "LiteralFiniteReal" else "FiniteReal") [.gt d (.int 0), .ne e (.int 0)]
    finiteZ (div (mul (.int 2) (integrandFor literal finiteX shifted)) (sub e (sq x)))

def infinityRealRuleFor (literal : Bool) : CalculusRule :=
  ruleFor literal (if literal then "LiteralInfinityReal" else "InfinityReal") [.ne d (.int 0), .gt e (.int 0)]
    infinityZ (div (integrandFor literal infinityX shifted) (mul (root e) x))

def infinityComplexRuleFor (literal : Bool) : CalculusRule :=
  ruleFor literal (if literal then "LiteralInfinityComplex" else "InfinityComplex")
    [.ne d (.int 0), .ne e (.int 0)] infinityZ (div (integrandFor literal infinityX shifted) (mul (root e) x))

def finiteRealRule : CalculusRule := finiteRealRuleFor false
def infinityRealRule : CalculusRule := infinityRealRuleFor false
def infinityComplexRule : CalculusRule := infinityComplexRuleFor false
abbrev literalWeightedFiniteRealRule := finiteRealRuleFor true
abbrev literalWeightedInfinityRealRule := infinityRealRuleFor true
abbrev literalWeightedInfinityComplexRule := infinityComplexRuleFor true

section Generic
variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

theorem root_data (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I)
    {δ ε q t : K} (hd : δ ≠ 0) (he : ε ≠ 0) (j : ℤ) (hj : q + (2 : K)⁻¹ = j)
    (hf : ∀ᶠ v in 𝓝 t, P.powDefined (δ + ε * v ^ 2) q) :
    let Y := fun v : K => I.root (δ + ε * v ^ 2) 2
    (Y t) ^ 2 = δ + ε * t ^ 2 ∧ Y t ≠ 0 ∧ HasStrictDerivAt Y (ε * t / Y t) t ∧
    I.rootDefined (δ + ε * t ^ 2) 2 ∧ P.powDefined (δ + ε * t ^ 2) (q + (2 : K)⁻¹) ∧
      P.pow (δ + ε * t ^ 2) q = P.pow (δ + ε * t ^ 2) (q + (2 : K)⁻¹) / Y t := by
  let u := δ + ε * t ^ 2
  let y := I.root u 2
  have hU : u ≠ 0 := L.pow.ne_zero _ _ hf.self_of_nhds
  have hroot := hf.mono fun _ hv => L.root_of_half _ _ j hv hj
  obtain ⟨hy₂, hny, hy'⟩ := hasStrictDerivAt_root_quadratic L Q
    (a := δ) (b := 0) (c := ε) (t := t) (by simp [hd, he])
    (by simpa using hroot)
  simp only [zero_mul, zero_add, add_zero] at hy₂ hny hy'
  have h' : HasStrictDerivAt (fun v : K => I.root (δ + ε * v ^ 2) 2) (ε * t / y) t := by
    refine hy'.congr_deriv ?_
    change 2 * ε * t * (2 * y)⁻¹ = ε * t / y
    field_simp [hny]
  refine ⟨hy₂, hny, h', hroot.self_of_nhds, ?_, ?_⟩
  · rw [hj]; exact L.pow.int_defined _ _ hU
  · have hk : q = (2 : K)⁻¹ + ((j - 1 : ℤ) : K) := by push_cast; linear_combination hj
    have hPow := (L.pow_eq_of_half_integer_exponent (j - 1) hf.self_of_nhds hk
      (r := y * u ^ (j - 1)) rfl).2
    rw [hPow, hj, L.pow.pow_int, zpow_sub₀ hU, zpow_one]
    change y * (u ^ j / u) = u ^ j / y
    rw [show u = y ^ 2 from hy₂.symm]
    field_simp [hny]

private theorem infinity_holds (literal : Bool) (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I)
    {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold I P env cs → env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "e") 2) :
    SubstitutionHoldsForAllExponents I P "x" (conditions ++ cs) (integrandFor literal x q) (.var "I1")
      [("I1", div (integrandFor literal infinityX shifted) (mul (root e) x))] [("I1", infinityZ)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [conditions, List.cons_append, List.nil_append, AllConditionsHold] at hc
  have hg := hcs env hc.2.2.2
  have hc' : AllConditionsHold I P env conditions := ⟨hc.1, hc.2.1, hc.2.2.1, trivial⟩
  simp only [conditions, m, p, shifted, q, add, div, mul] at hc'
  read_rule at hc'
  obtain ⟨-, -, hj⟩ := hc'
  rcases hj with ⟨j, hj⟩
  obtain ⟨hd, he, hρd⟩ := hg
  cases literal <;> simp only [infinityZ, infinityX, integrandFor, integrand, literalQuartic, ite_true,
    ite_false, Bool.false_eq_true, binomial, quartic, shifted, add, sub, mul, div, d, e, x, m, p, q, root, sq] <;> read_rule
  all_goals
    let Y := fun v : K => I.root (env "d" + env "e" * v ^ 2) 2
    let ρ := I.root (env "e") 2
    let z := fun v => Conic.infinity ρ v (Y v)
    have hρ : ρ ^ 2 = env "e" := L.root_sq _ hρd
    have hρ₀ : ρ ≠ 0 := L.root_ne_zero hρd he
    refine ⟨1, z, fun v => by simp [z, Conic.infinity, add_comm, Y, ρ], fun t hF => ?_⟩
    have hD := hF.mono fun _ hv => hv.1.2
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
      simp [hz₀, hρd, hρ₀, hF'.1.1, hF'.2, hN, show I.root (env "e") 2 = ρ from rfl]
    · rw [hInv']
      simp only [one_mul, hPow, show I.root (env "e") 2 = ρ from rfl]
      rw [show I.root (env "d" + env "e" * t ^ 2) 2 = Y t from rfl]
      field_simp [hρ₀, hz₀, hy₀]

private theorem finite_holds (literal : Bool) (L : InterpretationLaws I P) (Q : QuadraticRadicandNonzeroLaw I)
    {cs : List Condition}
    (hcs : ∀ env, AllConditionsHold I P env cs → env "d" ≠ 0 ∧ env "e" ≠ 0 ∧ I.rootDefined (env "d") 2 ∧
      ∀ u, I.rootDefined u 2 → I.root u 2 + I.root (env "d") 2 ≠ 0) :
    SubstitutionHoldsForAllExponents I P "x" (conditions ++ cs) (integrandFor literal x q) (.var "I1")
      [("I1", div (mul (.int 2) (integrandFor literal finiteX shifted)) (sub e (sq x)))] [("I1", finiteZ)] := by
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [conditions, List.cons_append, List.nil_append, AllConditionsHold] at hc
  obtain ⟨hd, he, hbD, hb⟩ := hcs env hc.2.2.2
  have hc' : AllConditionsHold I P env conditions := ⟨hc.1, hc.2.1, hc.2.2.1, trivial⟩
  simp only [conditions, m, p, shifted, q, add, div, mul] at hc'
  read_rule at hc'
  obtain ⟨-, -, ⟨j, hj⟩⟩ := hc'
  cases literal <;> simp only [finiteZ, finiteX, integrandFor, integrand, literalQuartic, ite_true,
    ite_false, Bool.false_eq_true, binomial, quartic, shifted, add, sub, mul, div, d, e, x, m, p, q, root, sq] <;> read_rule
  all_goals
    let Y := fun v : K => I.root (env "d" + env "e" * v ^ 2) 2
    let b := I.root (env "d") 2
    let z := fun v => Conic.finite (env "e") 0 b v (Y v)
    have hbSq : b ^ 2 = env "d" + env "e" * 0 ^ 2 := by simpa using L.root_sq _ hbD
    refine ⟨1, z, fun v => by simp [z, Conic.finite, div_eq_mul_inv, Y, b], fun t hF => ?_⟩
    have hD := hF.mono fun _ hv => hv.1.2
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
      simp [hbD, hz₀, hF'.1.1, hF'.2, hN, ← sub_eq_add_neg]
    · rw [hInv']
      simp only [one_mul, hPow, show I.root (env "d" + env "e" * t ^ 2) 2 = Y t from rfl,
        neg_one_mul, ← sub_eq_add_neg]
      change Y t ≠ 0 at hy₀
      field_simp [hz₀, hy₀]

end Generic

theorem infinity_real_rule_for_holds_real (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (infinityRealRuleFor literal) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine infinity_holds literal (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.ne d (.int 0), .gt e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  exact ⟨hc.1, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).2,
    ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.2).1⟩

theorem finite_real_rule_for_holds_real (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (finiteRealRuleFor literal) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  refine finite_holds literal (InterpretationLaws.realWithHeads E) (QuadraticRadicandNonzeroLaw.realWithHeads E)
    (cs := [.gt d (.int 0), .ne e (.int 0)]) fun env hc => ?_
  simp only [d, e] at hc
  read_rule at hc
  have hd : 0 < env "d" := hc.1
  exact ⟨hd.ne', hc.2, ((InterpretationLaws.realWithHeads E).root_of_pos _ hc.1).1,
    fun u _ => (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg u) (Real.sqrt_pos.2 hd)).ne'⟩


theorem infinityRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] infinityRealRule .real :=
  infinity_real_rule_for_holds_real false

theorem finiteRealRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] finiteRealRule .real :=
  finite_real_rule_for_holds_real false

theorem literal_weighted_finite_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalWeightedFiniteRealRule .real :=
  finite_real_rule_for_holds_real true

theorem literal_weighted_infinity_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalWeightedInfinityRealRule .real :=
  infinity_real_rule_for_holds_real true

private noncomputable abbrev complexField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private noncomputable abbrev complexPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
private abbrev DomainC (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (complexField E) (complexPowers E) PrincipalDomain.complex ["x", "I1"]

private theorem body_complex_domain (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) :
    DomainC E (Function.update env "x" v) (integrandFor literal x q) ↔
      ((complexPowers E).powDefined (env "f" * v) (env "m") ∧
        (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q")) ∧
      (complexPowers E).powDefined ((if literal then env "a" else env "a" + env "b" * v ^ 2) + env "c" * v ^ 4) (env "p") := by
  have L := InterpretationLaws.complexWithHeads E
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  cases literal <;> simp (config := { decide := true }) [integrandFor, integrand, literalQuartic, binomial,
    quartic, x, add, mul, d, e, m, p, q, sq, DomainC, HasValueOffCuts, Expr.variesWith, Expr.varList,
    Expr.closed, evalWithPowers, L.pow.pow_two, h4]

private theorem complex_root_coefficient (E : HeadInterpretation ℂ) (u : ℂ) : (complexField E).root u 2 ^ 2 = u := by
  exact complex_sqrt_sq u

theorem infinity_complex_rule_for_holds_complex (literal : Bool) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (infinityComplexRuleFor literal) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, infinityComplexRuleFor,
    ruleFor, ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    List.map_cons, List.map_nil, Prod.fst]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  let Y := fun v : ℂ => (complexField E).root (env "d" + env "e" * v ^ 2) 2
  let ρ := (complexField E).root (env "e") 2
  let z := fun v => Conic.infinity ρ v (Y v)
  have hd : env "d" ≠ 0 := by
    simpa [d, evalWithPowers] using (hc (.ne d (.int 0)) (by simp [conditions])).2.2
  have he : env "e" ≠ 0 := by
    simpa [e, evalWithPowers] using (hc (.ne e (.int 0)) (by simp [conditions])).2.2
  have hρ : ρ ^ 2 = env "e" := complex_root_coefficient E _
  have hρ₀ : ρ ≠ 0 := fun h => he (by rw [← hρ, h, zero_pow (by decide)])
  have hj₀ := (hc (.int shifted) (by simp [conditions])).2
  obtain ⟨j, hj₀⟩ := hj₀
  have hj : env "q" + (2 : ℂ)⁻¹ = j := by
    apply ((complexField E).toInt?_eq _ _).1 at hj₀
    simpa [shifted, add, div, mul, q, evalWithPowers, L.pow.pow_neg_one] using hj₀
  have hF' := hF.mono fun v h => (body_complex_domain literal E env v).1 h
  have data (s : ℂ) (hs : ∀ᶠ v in 𝓝 s, (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q")) :=
    root_data L (QuadraticRadicandNonzeroLaw.complexWithHeads E) hd he j hj hs
  have hd' := hF'.mono fun _ h => h.1.2
  obtain ⟨hySq, hy₀, hy', hYr, hN, hPow⟩ := data t hd'
  have hz₀ := Conic.infinity_regular hd hρ hySq
  have hzD := Conic.infinity_strict_deriv (Y := Y) hρ hy₀ hy'
  have hZval (v : ℂ) : substitutedValueAtWithPowers (complexField E) (complexPowers E) env [("I1", infinityZ)] "x" "I1" v = z v := by
    simp [substitutedValueAtWithPowers, infinityZ, binomial, x, d, e, root, add, mul, sq, evalWithPowers,
      L.pow.pow_two, z, Conic.infinity, ρ, Y]
  let H := div (integrandFor literal infinityX shifted) (mul (root e) x)
  let V := fun v : ℂ => (complexPowers E).pow (env "f" * v) (env "m")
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
    cases literal <;> simp (config := { decide := true }) [H, integrandFor, literalQuartic, DomainC, infinityX, integrand, binomial, quartic, x, d, e, m, p, shifted, q,
      root, add, mul, div, sub, sq, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
      evalWithPowers, L.pow.pow_two, h4, L.pow.pow_neg_one, PrincipalDomain.complex, intValue?_eq_some_iff,
      hZv, show (complexField E).root (env "e") 2 = ρ from rfl, hρ₀, ← sub_eq_add_neg, ← div_eq_mul_inv,
      -mul_inv_rev, -inv_div, hX', hv.1.1, hv.2, hvN] <;> simpa using hv.2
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
        (V t * N t * W t) / (ρ * z t) := by
      cases literal <;> simp [H, integrandFor, literalQuartic, V, N, W, infinityX, integrand, binomial, quartic, x, d, e, m, p, shifted, q, root, add, mul, div, sub,
        sq, evalWithPowers, L.pow.pow_two, h4, L.pow.pow_neg_one, ← sub_eq_add_neg, ← div_eq_mul_inv,
        -mul_inv_rev, -inv_div, show (complexField E).root (env "e") 2 = ρ from rfl, hX']
    rw [hEval] at hΦ'
    have hComp := hΦ'.comp t hzD.hasDerivAt
    have htval : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" t) (integrandFor literal x q) =
        V t * (N t / Y t) * W t := by
      cases literal <;> simp (config := { decide := true }) only [integrandFor, integrand, literalQuartic,
        ite_true, ite_false, Bool.false_eq_true, binomial, quartic, V, N, W, x, d, e, m, p, q, add, mul,
        sq, evalWithPowers, Function.update_self, Function.update_of_ne, String.reduceEq, ne_eq,
        not_false_eq_true, Int.cast_ofNat, L.pow.pow_two, h4] <;> rw [hPow]
    rw [htval]
    refine (hComp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · change Y t ≠ 0 at hy₀
      change z t ≠ 0 at hz₀
      change V t * N t * W t / (ρ * z t) * (ρ * z t / Y t) = _
      field_simp [hz₀, hy₀, hρ₀]
    · simp [Function.comp_apply, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hZval]

theorem infinityComplexRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] infinityComplexRule .complex :=
  infinity_complex_rule_for_holds_complex false

theorem literal_weighted_infinity_rule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] literalWeightedInfinityComplexRule .complex :=
  infinity_complex_rule_for_holds_complex true

/-- At a regular real point of a nondegenerate conic, at least one written
chart applies; prefer the finite chart when its anchor is real and nonzero. -/
theorem real_chart_cover {d e x : ℝ} (hd : d ≠ 0) (he : e ≠ 0) (h : 0 < d + e * x ^ 2) :
    (0 < d ∧ e ≠ 0) ∨ (d ≠ 0 ∧ 0 < e) := by
  by_cases hp : 0 < d
  · exact Or.inl ⟨hp, he⟩
  · refine Or.inr ⟨hd, lt_of_not_ge fun hn => ?_⟩
    linarith [mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg x)]

def zeroInterceptQuadratic (literal : Bool) : Expr :=
  add (if literal then .var "a" else add (.var "a") (mul (.var "b") x)) (mul (.var "c") (sq x))

namespace ZeroInterceptComplex

set_option maxHeartbeats 1200000

def halfWeight : Expr := div m (.int 2)
def phase : Expr := div x (root (binomial x))
def residualOrder : Expr := sub (add halfWeight shifted) (.int 1)

def residualFor (literal : Bool) : Expr := mul
  (div (mul (.pow (sq (.var "f")) halfWeight) (.pow e shifted)) (.int 2))
  (mul (.pow x residualOrder) (.pow (zeroInterceptQuadratic literal) p))

/-- On each principal chart `x/Sqrt[d+e*x²]` is constant when `d=0`;
retaining this multiplier preserves the source square-root sheet. -/
def ruleFor (literal : Bool) : CalculusRule where
  id := if literal then "integration.rubiExtension01_02_02_04ZeroInterceptLiteralComplex"
    else "integration.rubiExtension01_02_02_04ZeroInterceptComplex"
  shape := .antiderivSubst
  x := "x"
  body := integrandFor literal x q
  result := mul phase (.var "I1")
  independent := if literal then ["a", "c", "d", "e", "f", "m", "p", "q"] else ["a", "b", "c", "d", "e", "f", "m", "p", "q"]
  conditions := [.eq d (.int 0), .int halfWeight, .int shifted]
  integrals := [("I1", residualFor literal)]
  substs := [("I1", sq x)]
  priority := 100000
  description := "Extract the principal monomial radical before squaring the variable"
  provenance := ⟨.derived, []⟩

def rule : CalculusRule := ruleFor false
abbrev literalRule := ruleFor true

theorem rule_for_holds_complex (literal : Bool) : CalculusRule.HoldsForAllExponentsWithHeads [] (ruleFor literal) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    ruleFor, ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    List.map_cons, List.map_nil, Prod.fst]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  have hd : env "d" = 0 := by
    simpa [d, evalWithPowers] using (hc (.eq d (.int 0)) (by simp)).2.2
  obtain ⟨j, hj₀⟩ := (hc (.int halfWeight) (by simp)).2
  obtain ⟨k, hk₀⟩ := (hc (.int shifted) (by simp)).2
  have hj : env "m" * (2 : ℂ)⁻¹ = j := by
    apply ((complexField E).toInt?_eq _ _).1 at hj₀
    simpa [halfWeight, m, div, mul, evalWithPowers, L.pow.pow_neg_one] using hj₀
  have hk : env "q" + (2 : ℂ)⁻¹ = k := by
    apply ((complexField E).toInt?_eq _ _).1 at hk₀
    simpa [shifted, q, add, div, mul, evalWithPowers, L.pow.pow_neg_one] using hk₀
  have hm : env "m" = ((2 * j : ℤ) : ℂ) := by
    push_cast
    linear_combination (2 : ℂ) * hj
  let Y := fun v : ℂ => (complexField E).root (env "e" * v ^ 2) 2
  let κ := fun v : ℂ => v / Y v
  let U := fun v : ℂ => v ^ 2
  let T := fun v : ℂ => (if literal then env "a" else env "a" + env "b" * v) + env "c" * v ^ 2
  have hh (v : ℂ) : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have hF' := hF.mono fun v h => (body_complex_domain literal E env v).1 h
  have hqNear : ∀ᶠ v in 𝓝 t, (complexPowers E).powDefined (env "e" * v ^ 2) (env "q") := by
    simpa only [hd, zero_add] using hF'.mono fun v hv => hv.1.2
  have hne := mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hqNear.self_of_nhds)
  have ht : t ≠ 0 := fun h => hne.2 (by simp [h])
  have hU : HasStrictDerivAt U (2 * t) t := by simpa [U] using (hasStrictDerivAt_id t).fun_pow 2
  have hdom (v : ℂ) (hv : (complexPowers E).powDefined (env "e" * v ^ 2) (env "q")) :
      (complexField E).rootDefined (env "e" * v ^ 2) 2 ∧ Y v ≠ 0 := by
    have hr := L.root_of_half _ _ k hv hk
    exact ⟨hr, L.root_ne_zero hr (L.pow.ne_zero _ _ hv)⟩
  obtain ⟨hRoot, hYn⟩ := hdom t hqNear.self_of_nhds
  let D₀ := env "e" * t ^ 2
  have hYSq : Y t ^ 2 = D₀ := L.root_sq _ hRoot
  have hYD := (L.hasDerivAt_root_comp (hU.hasDerivAt.const_mul (env "e")) hRoot
    (L.pow.ne_zero _ _ hqNear.self_of_nhds)).1
  have hqVal : (complexPowers E).pow D₀ (env "q") = D₀ ^ k / Y t := by
    have hD₀ : D₀ ≠ 0 := L.pow.ne_zero _ _ hqNear.self_of_nhds
    have hq := hqNear.self_of_nhds
    have hk' : env "q" = (2 : ℂ)⁻¹ + ((k - 1 : ℤ) : ℂ) := by push_cast; linear_combination hk
    rw [(L.pow_eq_of_half_integer_exponent (k - 1) hq hk' (r := Y t * D₀ ^ (k - 1)) rfl).2,
      zpow_sub₀ hD₀, zpow_one, ← hYSq]
    field_simp [hYn]
  have hconst : ∀ᶠ v in 𝓝 t, κ v = κ t := by
    apply eventually_const_of_sq (K := (env "e")⁻¹)
      (continuousAt_id.div hYD.continuousAt hYn) (inv_ne_zero hne.1)
    filter_upwards [hqNear] with v hv
    have hv' := mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hv)
    have hs : Y v ^ 2 = env "e" * v ^ 2 := L.root_sq _ (hdom v hv).1
    change (v / Y v) ^ 2 = _
    rw [div_pow, hs]
    field_simp [hv'.1, hv'.2]
    exact div_self (fun h => hv'.2 (by simp [h]))
  have hZ (v : ℂ) : substitutedValueAtWithPowers (complexField E) (complexPowers E) env [("I1", sq x)] "x" "I1" v = U v := by
    simp [substitutedValueAtWithPowers, sq, x, evalWithPowers, L.pow.pow_two, U]
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  have hpw (z : ℂ) : (complexPowers E).pow z ((j : ℂ) + k + -1) = z ^ (j + k - 1) := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg, sub_eq_add_neg] using L.pow.pow_int z (j + k - 1)
  have hN : ∀ᶠ v in 𝓝 t, DomainC E (Function.update env "x" (U v)) (residualFor literal) := by
    filter_upwards [hF', hqNear] with v hv hvq
    have hf := (mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hv.1.1)).1
    have hvn := (mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hvq)).2
    have hj' : (complexPowers E).powDefined (env "f" ^ 2) (j : ℂ) := L.pow.int_defined _ _ (pow_ne_zero _ hf)
    have hvj : (complexPowers E).powDefined (v ^ 2) ((j : ℂ) + k + -1) := by
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg, sub_eq_add_neg] using
        L.pow.int_defined (v ^ 2) (j + k - 1) hvn
    have hek : (complexPowers E).powDefined (env "e") (k : ℂ) := L.pow.int_defined _ _ hne.1
    cases literal <;> simp (config := { decide := true }) [residualFor, zeroInterceptQuadratic, residualOrder, DomainC, halfWeight, shifted, e, x, m, q, p, sq, div, sub, mul, add,
      HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, L.pow.pow_two, U,
      L.pow.pow_neg_one, PrincipalDomain.complex, hj, hk, hj', hvj, hek, hf, hvn, hne.1, hh] <;> simpa using hv.2
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl : i = ("I1", residualFor literal) := by simpa using hi
    refine ⟨Filter.Eventually.of_forall fun v g hg => ?_, ?_⟩
    · obtain rfl : sq x = g := by simpa using hg
      simp [sq, x, HasValueOffCuts, evalWithPowers]
    · rw [hZ, ← hU.map_nhds_eq (mul_ne_zero two_ne_zero ht)]
      exact hN
  · intro Φ hΦ
    have hΦ' := hΦ ("I1", residualFor literal) (by simp)
    simp only [Prod.fst, Prod.snd, hZ] at hΦ'
    let w := fun v : ℂ => (complexPowers E).pow (T (U v)) (env "p")
    have hEval : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" (U t)) (residualFor literal) =
        ((env "f" ^ 2) ^ j * (t ^ 2) ^ j * (env "e" * t ^ 2) ^ k * w t) / (2 * t ^ 2) := by
      cases literal <;> simp [residualFor, zeroInterceptQuadratic, residualOrder, w, T, U, halfWeight, shifted, e, x, m, q, p, sq, div, sub, mul, add,
        evalWithPowers, L.pow.pow_two, L.pow.pow_neg_one, hj, hk, L.pow.pow_int, hpw, div_eq_mul_inv,
        zpow_sub₀ hne.2, zpow_add₀ hne.2, mul_zpow] <;> ring
    rw [hEval] at hΦ'
    have hSrc : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" t) (integrandFor literal x q) =
        ((env "f" ^ 2) ^ j * (t ^ 2) ^ j) * (((env "e" * t ^ 2) ^ k) / Y t) * w t := by
      cases literal <;> simp only [integrandFor, integrand, literalQuartic, Bool.false_eq_true, ite_true, ite_false, binomial, WrittenConic.quartic, T, U, w, x, d, e, m, q, p, sq, add, mul, evalWithPowers, Function.update_self,
        Function.update_of_ne, String.reduceEq, not_false_eq_true, Int.cast_ofNat, L.pow.pow_two,
        h4, hd, zero_add, ← hh t] <;>
      simp (config := { decide := true }) only [Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
        hd, zero_add] <;>
      change _ * (complexPowers E).pow D₀ (env "q") * _ = _ <;>
      rw [hm, L.pow.pow_int, hqVal, zpow_mul, zpow_ofNat, mul_pow, mul_zpow]
    have hassign (v : ℂ) : evalWithPowers (complexField E) (complexPowers E)
        (assignmentWithSubstitutedIntegralValuesWithPowers (complexField E) (complexPowers E) env ["I1"] [("I1", sq x)] Φ "x" v)
        (mul phase (.var "I1")) = κ v * Φ "I1" (U v) := by
      simp [phase, κ, Y, binomial, x, d, e, root, div, mul, add, sq, evalWithPowers,
        assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
        L.pow.pow_two, L.pow.pow_neg_one, hd, div_eq_mul_inv, U]
    refine ⟨?_, ?_⟩
    · filter_upwards [hqNear] with v hv
      obtain ⟨hroot, hnonzero⟩ := hdom v hv
      simp (config := { decide := true }) [phase, binomial, x, d, e, root, div, mul, add, sq, HasValueOffCuts, Expr.variesWith,
        Expr.varList, Expr.closed, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
        hZ, L.pow.pow_two, hd, PrincipalDomain.complex, hroot, Y, hnonzero]
    · rw [hSrc]
      refine ((hΦ'.comp t hU.hasDerivAt).const_mul (κ t)).congr_deriv (?_) |>.congr_of_eventuallyEq ?_
      · change (t / Y t) * (_ / (2 * t ^ 2) * (2 * t)) = _
        field_simp [ht, hYn]
      · filter_upwards [hconst] with v hv
        rw [hassign, hv]
        rfl

theorem rule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] rule .complex := rule_for_holds_complex false

theorem literal_rule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] literalRule .complex :=
  rule_for_holds_complex true

end ZeroInterceptComplex

namespace UnweightedZeroInterceptComplex

set_option maxHeartbeats 1200000

def phase : Expr := div x (root (binomial x))
def residualOrder : Expr := sub shifted (.int 1)

def residualFor (literal : Bool) : Expr := mul
  (div (.pow e shifted) (.int 2))
  (mul (.pow x residualOrder) (.pow (zeroInterceptQuadratic literal) p))

/-- On each principal chart `x/Sqrt[d+e*x²]` is constant when `d=0`;
retaining this multiplier preserves the source square-root sheet. -/
def ruleFor (literal : Bool) : CalculusRule where
  id := if literal then "integration.rubiExtension01_02_02_03ZeroInterceptLiteralComplex"
    else "integration.rubiExtension01_02_02_03ZeroInterceptComplex"
  shape := .antiderivSubst
  x := "x"
  body := unweightedIntegrandFor literal x q
  result := mul phase (.var "I1")
  independent := if literal then ["a", "c", "d", "e", "p", "q"] else ["a", "b", "c", "d", "e", "p", "q"]
  conditions := [.eq d (.int 0), .int shifted]
  integrals := [("I1", residualFor literal)]
  substs := [("I1", sq x)]
  priority := 100000
  description := "Extract the principal monomial radical before squaring the variable"
  provenance := ⟨.derived, []⟩

def rule : CalculusRule := ruleFor false
abbrev literalRule := ruleFor true

private theorem source_domain (literal : Bool) (E : HeadInterpretation ℂ) (env : String → ℂ) (v : ℂ) :
    DomainC E (Function.update env "x" v) (unweightedIntegrandFor literal x q) ↔
      (complexPowers E).powDefined (env "d" + env "e" * v ^ 2) (env "q") ∧
      (complexPowers E).powDefined ((if literal then env "a" else env "a" + env "b" * v ^ 2) + env "c" * v ^ 4) (env "p") := by
  let L := InterpretationLaws.complexWithHeads E
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  cases literal <;> simp only [unweightedIntegrandFor, literalQuartic, unweightedIntegrand, binomial, quartic, x, add, mul, d, e, p, q, sq, DomainC, HasValueOffCuts, Bool.false_eq_true, ite_true, ite_false] <;>
  simp (config := { decide := true }) [Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, L.pow.pow_two, h4]

theorem rule_for_holds_complex (literal : Bool) : CalculusRule.HoldsForAllExponentsWithHeads [] (ruleFor literal) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain,
    ruleFor, ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    List.map_cons, List.map_nil, Prod.fst]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  have hd : env "d" = 0 := by
    simpa [d, evalWithPowers] using (hc (.eq d (.int 0)) (by simp)).2.2
  obtain ⟨k, hk₀⟩ := (hc (.int shifted) (by simp)).2
  have hk : env "q" + (2 : ℂ)⁻¹ = k := by
    apply ((complexField E).toInt?_eq _ _).1 at hk₀
    simpa [shifted, q, add, div, mul, evalWithPowers, L.pow.pow_neg_one] using hk₀
  let Y := fun v : ℂ => (complexField E).root (env "e" * v ^ 2) 2
  let κ := fun v : ℂ => v / Y v
  let U := fun v : ℂ => v ^ 2
  let T := fun v : ℂ => (if literal then env "a" else env "a" + env "b" * v) + env "c" * v ^ 2
  have hh (v : ℂ) : (v ^ 2) ^ 2 = v ^ 4 := by ring
  have hF' := hF.mono fun v h => (source_domain literal E env v).1 h
  have hqNear : ∀ᶠ v in 𝓝 t, (complexPowers E).powDefined (env "e" * v ^ 2) (env "q") := by
    simpa only [hd, zero_add] using hF'.mono fun v hv => hv.1
  have hne := mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hqNear.self_of_nhds)
  have ht : t ≠ 0 := fun h => hne.2 (by simp [h])
  have hU : HasStrictDerivAt U (2 * t) t := by simpa [U] using (hasStrictDerivAt_id t).fun_pow 2
  have hdom (v : ℂ) (hv : (complexPowers E).powDefined (env "e" * v ^ 2) (env "q")) :
      (complexField E).rootDefined (env "e" * v ^ 2) 2 ∧ Y v ≠ 0 := by
    have hr := L.root_of_half _ _ k hv hk
    exact ⟨hr, L.root_ne_zero hr (L.pow.ne_zero _ _ hv)⟩
  obtain ⟨hRoot, hYn⟩ := hdom t hqNear.self_of_nhds
  let D₀ := env "e" * t ^ 2
  have hYSq : Y t ^ 2 = D₀ := L.root_sq _ hRoot
  have hYD := (L.hasDerivAt_root_comp (hU.hasDerivAt.const_mul (env "e")) hRoot
    (L.pow.ne_zero _ _ hqNear.self_of_nhds)).1
  have hqVal : (complexPowers E).pow D₀ (env "q") = D₀ ^ k / Y t := by
    have hD₀ : D₀ ≠ 0 := L.pow.ne_zero _ _ hqNear.self_of_nhds
    have hq := hqNear.self_of_nhds
    have hk' : env "q" = (2 : ℂ)⁻¹ + ((k - 1 : ℤ) : ℂ) := by push_cast; linear_combination hk
    rw [(L.pow_eq_of_half_integer_exponent (k - 1) hq hk' (r := Y t * D₀ ^ (k - 1)) rfl).2,
      zpow_sub₀ hD₀, zpow_one, ← hYSq]
    field_simp [hYn]
  have hconst : ∀ᶠ v in 𝓝 t, κ v = κ t := by
    apply eventually_const_of_sq (K := (env "e")⁻¹)
      (continuousAt_id.div hYD.continuousAt hYn) (inv_ne_zero hne.1)
    filter_upwards [hqNear] with v hv
    have hv' := mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hv)
    have hs : Y v ^ 2 = env "e" * v ^ 2 := L.root_sq _ (hdom v hv).1
    change (v / Y v) ^ 2 = _
    rw [div_pow, hs]
    field_simp [hv'.1, hv'.2]
    exact div_self (fun h => hv'.2 (by simp [h]))
  have hZ (v : ℂ) : substitutedValueAtWithPowers (complexField E) (complexPowers E) env [("I1", sq x)] "x" "I1" v = U v := by
    simp [substitutedValueAtWithPowers, sq, x, evalWithPowers, L.pow.pow_two, U]
  have h4 (u : ℂ) : (complexPowers E).pow u 4 = u ^ 4 := by simpa using L.pow.pow_int u 4
  have hpw (z : ℂ) : (complexPowers E).pow z ((k : ℂ) + -1) = z ^ (k - 1) := by
    simpa only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg, sub_eq_add_neg] using L.pow.pow_int z (k - 1)
  have hN : ∀ᶠ v in 𝓝 t, DomainC E (Function.update env "x" (U v)) (residualFor literal) := by
    filter_upwards [hF', hqNear] with v hv hvq
    have hvn := (mul_ne_zero_iff.1 (L.pow.ne_zero _ _ hvq)).2
    have hvj : (complexPowers E).powDefined (v ^ 2) ((k : ℂ) + -1) := by
      simpa only [Int.cast_sub, Int.cast_add, Int.cast_one, Int.cast_neg, sub_eq_add_neg] using
        L.pow.int_defined (v ^ 2) (k - 1) hvn
    have hek : (complexPowers E).powDefined (env "e") (k : ℂ) := L.pow.int_defined _ _ hne.1
    cases literal <;> simp (config := { decide := true }) [residualFor, zeroInterceptQuadratic, residualOrder, DomainC, shifted, e, x, q, p, sq, div, sub, mul, add,
      HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers, L.pow.pow_two, U,
      L.pow.pow_neg_one, PrincipalDomain.complex, hk, hvj, hek, hvn, hne.1, hh] <;> simpa using hv.2
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl : i = ("I1", residualFor literal) := by simpa using hi
    refine ⟨Filter.Eventually.of_forall fun v g hg => ?_, ?_⟩
    · obtain rfl : sq x = g := by simpa using hg
      simp [sq, x, HasValueOffCuts, evalWithPowers]
    · rw [hZ, ← hU.map_nhds_eq (mul_ne_zero two_ne_zero ht)]
      exact hN
  · intro Φ hΦ
    have hΦ' := hΦ ("I1", residualFor literal) (by simp)
    simp only [Prod.fst, Prod.snd, hZ] at hΦ'
    let w := fun v : ℂ => (complexPowers E).pow (T (U v)) (env "p")
    have hEval : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" (U t)) (residualFor literal) =
        ((env "e" * t ^ 2) ^ k * w t) / (2 * t ^ 2) := by
      cases literal <;> simp [residualFor, zeroInterceptQuadratic, residualOrder, w, T, U, shifted, e, x, q, p, sq, div, sub, mul, add,
        evalWithPowers, L.pow.pow_two, L.pow.pow_neg_one, hk, L.pow.pow_int, hpw, div_eq_mul_inv,
        zpow_sub₀ hne.2, mul_zpow] <;> ring
    rw [hEval] at hΦ'
    have hSrc : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" t) (unweightedIntegrandFor literal x q) =
        (((env "e" * t ^ 2) ^ k) / Y t) * w t := by
      cases literal <;> simp only [unweightedIntegrandFor, unweightedIntegrand, literalQuartic, Bool.false_eq_true, ite_true, ite_false, binomial, WrittenConic.quartic, T, U, w, x, d, e, m, q, p, sq, add, mul, evalWithPowers, Function.update_self,
        Function.update_of_ne, String.reduceEq, not_false_eq_true, Int.cast_ofNat, L.pow.pow_two,
        h4, hd, zero_add, ← hh t] <;>
      simp (config := { decide := true }) only [Function.update_of_ne, ne_eq, String.reduceEq, not_false_eq_true,
        hd, zero_add] <;>
      change (complexPowers E).pow D₀ (env "q") * _ = _ <;>
      rw [hqVal]
    have hassign (v : ℂ) : evalWithPowers (complexField E) (complexPowers E)
        (assignmentWithSubstitutedIntegralValuesWithPowers (complexField E) (complexPowers E) env ["I1"] [("I1", sq x)] Φ "x" v)
        (mul phase (.var "I1")) = κ v * Φ "I1" (U v) := by
      simp [phase, κ, Y, binomial, x, d, e, root, div, mul, add, sq, evalWithPowers,
        assignmentWithSubstitutedIntegralValuesWithPowers, substitutedValueAtWithPowers,
        L.pow.pow_two, L.pow.pow_neg_one, hd, div_eq_mul_inv, U]
    refine ⟨?_, ?_⟩
    · filter_upwards [hqNear] with v hv
      obtain ⟨hroot, hnonzero⟩ := hdom v hv
      simp (config := { decide := true }) [phase, binomial, x, d, e, root, div, mul, add, sq, HasValueOffCuts, Expr.variesWith,
        Expr.varList, Expr.closed, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers,
        hZ, L.pow.pow_two, hd, PrincipalDomain.complex, hroot, Y, hnonzero]
    · rw [hSrc]
      refine ((hΦ'.comp t hU.hasDerivAt).const_mul (κ t)).congr_deriv (?_) |>.congr_of_eventuallyEq ?_
      · change (t / Y t) * (_ / (2 * t ^ 2) * (2 * t)) = _
        field_simp [ht, hYn]
      · filter_upwards [hconst] with v hv
        rw [hassign, hv]
        rfl

theorem rule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] rule .complex := rule_for_holds_complex false

theorem literal_rule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] literalRule .complex :=
  rule_for_holds_complex true

end UnweightedZeroInterceptComplex

end OSR.RubiExtension.Trinomials.WrittenConic

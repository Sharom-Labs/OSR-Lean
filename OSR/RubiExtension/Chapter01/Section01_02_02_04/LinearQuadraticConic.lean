module

public import OSR.Heads.Polynomial
public import OSR.RubiExtension.Chapter01.Section01_02_02_04.ConicRules
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import OSR.Toolkit.EulerSubstitutions
import OSR.Toolkit.RealPowers
import OSR.Toolkit.ReciprocalPowers
import OSR.Toolkit.SqrtRatio
import OSR.Toolkit.SubstitutionDomain

@[expose] public section

/-! # Quadratic conic with rational weight

After `u=x²` removes the zero-intercept radical, the surviving even quartic
is a general quadratic in `u`, including a linear term in that variable.
The Euler chart sends a rational weight times a half order to the shared
rational terminal. The integer part of the radicand power joins the weight.
-/
namespace OSR.RubiExtension.Trinomials.LinearQuadraticConic

open OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology
open WrittenConic (add mul div sub sq root x p)

def a : Expr := .var "a"
def b : Expr := .var "b"
def c : Expr := .var "c"
def quadraticExpr (v : Expr) : Expr := add (add a (mul b v)) (mul c (sq v))
def weight (v : Expr) : Expr := div (.fn "P" (.args [v])) (.fn "Q" (.args [v]))
def integrand (v exp : Expr) : Expr := mul (weight v) (.pow (quadraticExpr v) exp)
def poly (f : String) : Condition := .pred ⟨"rubi1", "PolyQ"⟩ "x" (.args [(.fn f (.args [x]))]) (.args [])
noncomputable def heads : List HeadSemantics := [Heads.isPolynomial]
def shift : Expr := add p (div (.int 1) (.int 2))
def discr : Expr := sub (sq b) (mul (mul (.int 4) a) c)
def z : Expr := add (mul (root c) x) (root (quadraticExpr x))
def den : Expr := add b (mul (mul (.int 2) (root c)) x)
def inverse : Expr := div (sub (sq x) a) den
def residual : Expr := div (mul (.int 2) (integrand inverse shift)) den

def common : List Condition := [.int shift, .ne discr (.int 0), poly "P", poly "Q"]

def rule (tag : String) (extra : List Condition) : CalculusRule where
  id := "integration.rubiExtension01_02_02_04LinearQuadraticConic" ++ tag
  shape := .antiderivSubst
  x := "x"
  body := integrand x p
  result := .var "I1"
  independent := ["a", "b", "c", "p"]
  conditions := common ++ extra
  integrals := [("I1", residual)]
  substs := [("I1", z)]
  priority := 100000
  description := "Rationalize the general quadratic radical left by the square substitution"
  provenance := ⟨.derived, []⟩

def realRule : CalculusRule := rule "Real" [.ge c (.int 0)]
def complexRule : CalculusRule := rule "Complex" []

/-- Every former integer monomial weight comes from a polynomial quotient
with its denominator nonzero wherever the old weight was defined. -/
theorem monomial_weight {K : Type} [Field K] (m : ℤ) (t : K) (ht : m < 0 → t ≠ 0) :
    let N := (Polynomial.X : Polynomial K) ^ m.toNat
    let D := (Polynomial.X : Polynomial K) ^ (-m).toNat
    D.eval t ≠ 0 ∧ N.eval t / D.eval t = t ^ m := by
  cases m with
  | ofNat n => simp
  | negSucc n =>
    have hn := ht (by omega)
    simp [hn, zpow_negSucc]

section Chart
variable {K : Type} [RCLike K] {I : FieldInterpretation K} {P : PowerExtension I}

private theorem chart (L : InterpretationLaws I P) (N : QuadraticRadicandNonzeroLaw I)
    {α β γ t exp ρ : K} (hΔ : β ^ 2 - 4 * α * γ ≠ 0) (hρ : ρ ^ 2 = γ)
    (j : ℤ) (hj : exp + (2 : K)⁻¹ = j)
    (h : ∀ᶠ v in 𝓝 t, P.powDefined (α + β * v + γ * v ^ 2) exp) :
    let B := fun v : K => α + β * v + γ * v ^ 2
    let Y := fun v : K => I.root (B v) 2
    let Z := fun v : K => ρ * v + Y v
    let D := β + 2 * ρ * Z t
    let Z' := ρ + (β + 2 * γ * t) * (2 * Y t)⁻¹
    I.rootDefined (B t) 2 ∧ Y t ≠ 0 ∧ HasStrictDerivAt Z Z' t ∧ D ≠ 0 ∧ Z' ≠ 0 ∧
      (Z t ^ 2 - α) * D⁻¹ = t ∧
      P.powDefined (B t) (exp + (2 : K)⁻¹) ∧
      P.pow (B t) exp = P.pow (B t) (exp + (2 : K)⁻¹) / Y t ∧
      2 * (Y t * D⁻¹ * Z') = 1 := by
  intro B Y Z D Z'
  have hB := L.pow.ne_zero _ _ h.self_of_nhds
  have hRoot := h.mono fun _ hv => L.root_of_half _ _ j hv hj
  obtain ⟨hS, hY, hDer⟩ := hasStrictDerivAt_root_quadratic L N hΔ hRoot
  obtain ⟨hDen, hInv, -, hKey⟩ := euler_substitution_of_sqrt_leading_coefficient hΔ hρ hS hY (y := Z t) rfl
  have hZ : HasStrictDerivAt Z Z' t := by
    simpa [Z, Y, B, Z'] using (((hasStrictDerivAt_id t).const_mul ρ).fun_add hDer)
  change 2 * (Y t * D⁻¹ * Z') = 1 at hKey
  have hNZ : Z' ≠ 0 := fun hh => by rw [hh, mul_zero, mul_zero] at hKey; norm_num at hKey
  refine ⟨hRoot.self_of_nhds, hY, hZ, hDen, hNZ, ?_, ?_, ?_, hKey⟩
  · rw [show Z t ^ 2 - α = -1 * α + Z t ^ 2 by ring]
    exact hInv
  · rw [hj]
    exact L.pow.int_defined _ _ hB
  · have he : exp = (2 : K)⁻¹ + ((j - 1 : ℤ) : K) := by push_cast; linear_combination hj
    rw [(L.pow_eq_of_half_integer_exponent (j - 1) h.self_of_nhds he (r := Y t * B t ^ (j - 1)) rfl).2,
      hj, L.pow.pow_int, zpow_sub₀ hB, zpow_one]
    change Y t * (B t ^ j / B t) = B t ^ j / Y t
    have heq : Y t ^ 2 = B t := hS
    rw [← heq]
    field_simp [hY]

end Chart

theorem realRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads heads realRule .real := by
  refine ⟨by simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.substitution_holds_of_integrand_values fun env hc => ?_
  simp only [realRule, rule, common, List.cons_append, List.nil_append,
    shift, discr, a, b, c, p, WrittenConic.sq, sub, mul, add, div] at hc
  read_rule at hc
  obtain ⟨⟨j, hj⟩, hΔ, -, -, hC⟩ := hc
  have hc₀ : 0 ≤ env "c" := hC.elim (fun h => ((realWithHeads_lt E _ _).mp h).le) (fun h => h.ge)
  have hΔ' : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hΔ
  let I := FieldInterpretation.real.withHeadInterpretation E
  let ρ := I.root (env "c") 2
  have hρd : I.rootDefined (env "c") 2 := ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), hc₀⟩
  have hρ := L.root_sq _ hρd
  let B := fun v : ℝ => env "a" + env "b" * v + env "c" * v ^ 2
  let Y := fun v : ℝ => I.root (B v) 2
  let Z := fun v : ℝ => ρ * v + Y v
  simp only [realRule, rule, z, residual, inverse, den, integrand, quadraticExpr, shift, discr, a, b, c, weight, p, WrittenConic.sq, root, sub, mul, add, div, x]
  read_rule
  refine ⟨1, Z, fun v => by rfl, fun t hF => ?_⟩
  have hj' : env "p" + (2 : ℝ)⁻¹ = j := by simpa only [one_mul] using hj
  obtain ⟨hr, hY, hZ, hn, hZ', hX, hN, hPow, hkey⟩ :=
    chart L (QuadraticRadicandNonzeroLaw.realWithHeads E) hΔ' hρ j hj' (hF.mono fun v h => h.2)
  let D := env "b" + 2 * ρ * Z t
  let Z' := ρ + (env "b" + 2 * env "c" * t) * (2 * Y t)⁻¹
  have hXi : (Z t ^ 2 + -env "a") * (env "b" + 2 * I.root (env "c") 2 * Z t)⁻¹ = t := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using hX
  dsimp only [I] at hXi hρd
  refine ⟨Z', ⟨hρd, hr⟩, hZ, hZ', ?_, ?_, fun _ => by simp⟩
  · have hDen : env "b" + 2 * I.root (env "c") 2 * Z t ≠ 0 := hn
    have hRad : (PowerExtension.realWithHeads E).powDefined (B t) (env "p" + 2⁻¹) := hN
    dsimp only [I] at hDen
    simp [L.pow.pow_two, L.pow.pow_neg_one, intValue?_eq_some_iff, neg_one_mul, one_mul, hXi, hρd, hDen, hF.self_of_nhds.1, B, hRad, not_false_eq_true, true_and, and_true]
  · simp only [L.pow.pow_two, L.pow.pow_neg_one, neg_one_mul, hXi, one_mul]
    change _ * _ = (2 * (_ * _) * D⁻¹) * Z'
    rw [hPow]
    have hk : 2 * (D⁻¹ * Z') = (Y t)⁻¹ := by
      apply (mul_right_cancel₀ hY)
      rw [inv_mul_cancel₀ hY, ← hkey]
      ring
    rw [div_eq_mul_inv, ← hk]
    ring

private noncomputable abbrev complexField (E : HeadInterpretation ℂ) := FieldInterpretation.complex.withHeadInterpretation E
private noncomputable abbrev complexPowers (E : HeadInterpretation ℂ) := PowerExtension.complexWithHeads E
private abbrev DomainC (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (complexField E) (complexPowers E) PrincipalDomain.complex ["x", "I1"]

set_option maxHeartbeats 900000 in
theorem complexRule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads heads complexRule .complex := by
  refine ⟨by simp [heads, AllHeadsHaveMeaning, Heads.isPolynomial], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, complexRule, rule,
    ne_self_iff_false, not_false_eq_true, false_implies, true_and, List.not_mem_nil, forall_const,
    undefinedOnBranchCutsOf, undefinedAtZerosOf, CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles,
    List.map_cons, List.map_nil, Prod.fst, List.append_nil]
  refine ⟨fun _ _ _ _ => trivial, ?_⟩
  intro env hc t hF
  obtain ⟨j, hj₀⟩ := (hc (.int shift) (by simp [common])).2
  have hj : env "p" + (2 : ℂ)⁻¹ = j := by
    apply ((complexField E).toInt?_eq _ _).1 at hj₀
    simpa [shift, add, div, mul, p, evalWithPowers, L.pow.pow_neg_one] using hj₀
  have hΔ : env "b" ^ 2 - 4 * env "a" * env "c" ≠ 0 := by
    simpa [discr, a, b, c, WrittenConic.sq, sub, add, mul, evalWithPowers, L.pow.pow_two, sub_eq_add_neg] using
      (hc (.ne discr (.int 0)) (by simp [common])).2.2
  let B := fun v : ℂ => env "a" + env "b" * v + env "c" * v ^ 2
  let ρ := (complexField E).root (env "c") 2
  let Y := fun v : ℂ => (complexField E).root (B v) 2
  let Z := fun v : ℂ => ρ * v + Y v
  let D := fun v => env "b" + 2 * ρ * Z v
  have hρ : ρ ^ 2 = env "c" := complex_sqrt_sq (env "c")
  have data (v : ℂ) (hv : DomainC E (Function.update env "x" v) (integrand x p)) :
      ((complexField E).ext.fnDefined "P" [v] ∧ (complexField E).ext.fnDefined "Q" [v] ∧ (complexField E).ext.fn "Q" [v] ≠ 0) ∧ (complexPowers E).powDefined (B v) (env "p") := by
    simp (config := { decide := true }) [DomainC, integrand, quadraticExpr, x, weight, p, a, b, c, add, mul,
      div, WrittenConic.sq, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, evalWithPowers,
      ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, L.pow.pow_two, B, PrincipalDomain.complex,
      intValue?_eq_some_iff] at hv
    exact ⟨⟨hv.1.1, hv.1.2.1, hv.1.2.2.elim id (L.pow.ne_zero _ _)⟩, hv.2⟩
  have hS := hF.mono fun v hv => data v hv
  have hP := hS.mono fun v hv => hv.2
  have geometry (v : ℂ) (hv : ∀ᶠ u in 𝓝 v, (complexPowers E).powDefined (B u) (env "p")) :=
    chart L (QuadraticRadicandNonzeroLaw.complexWithHeads E) hΔ hρ j hj hv
  obtain ⟨_, hY, hZ, _, hZ', hX, _, hPow, hkey⟩ := geometry t hP
  let Z' := ρ + (env "b" + 2 * env "c" * t) * (2 * Y t)⁻¹
  have hEvalZ (v : ℂ) : substitutedValueAtWithPowers (complexField E) (complexPowers E) env [("I1", z)] "x" "I1" v = Z v := by
    simp [substitutedValueAtWithPowers, z, quadraticExpr, a, b, c, root, add, mul, x, WrittenConic.sq, evalWithPowers,
      L.pow.pow_two, Z, B, Y, ρ]
  have hZdom (v : ℂ) (hv : (complexPowers E).powDefined (B v) (env "p")) : DomainC E (Function.update env "x" v) z := by
    have hd := L.root_of_half _ _ j hv hj
    simp (config := { decide := true }) [DomainC, z, quadraticExpr, a, b, c, x, root, add, mul, WrittenConic.sq, evalWithPowers,
      HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed, L.pow.pow_two, PrincipalDomain.complex, B] at hd ⊢
    exact ⟨(intValue?_eq_some_iff _ _).2 (by norm_num), hd⟩
  have hnear : ∀ᶠ v in 𝓝 t, DomainC E (Function.update env "x" (Z v)) residual := by
    filter_upwards [hS, hP.eventually_nhds] with v hv hv'
    obtain ⟨-, -, -, hd, -, hi, hn, -, -⟩ := geometry v hv'
    have hd' : env "b" + 2 * (complexField E).root (env "c") 2 * Z v ≠ 0 := hd
    have hi' : (Z v ^ 2 + -env "a") * (env "b" + 2 * (complexField E).root (env "c") 2 * Z v)⁻¹ = v := by
      simpa only [← sub_eq_add_neg] using hi
    simp (config := { decide := true }) [residual, DomainC, integrand, quadraticExpr, shift, den, inverse, a, b, c, weight, p, x,
      root, add, sub, mul, div, WrittenConic.sq, HasValueOffCuts, Expr.variesWith, Expr.varList, Expr.closed,
      evalWithPowers, L.pow.pow_two, L.pow.pow_neg_one, ArgumentsHaveValuesOffCuts, evalArgumentsWithPowers, PrincipalDomain.complex, intValue?_eq_some_iff, hd', hi', hv.1, hn]
  refine ⟨?_, ?_⟩
  · intro i hi
    obtain rfl : i = ("I1", residual) := by simpa using hi
    refine ⟨hP.mono (fun v hv g hg => ?_), ?_⟩
    · obtain rfl : z = g := by simpa using hg
      exact hZdom v hv
    · rw [hEvalZ, ← hZ.map_nhds_eq hZ']
      exact hnear
  · intro Φ hΦ
    refine ⟨Filter.Eventually.of_forall fun _ => trivial, ?_⟩
    have hΦ' := hΦ ("I1", residual) (by simp)
    simp only [Prod.fst, Prod.snd, hEvalZ] at hΦ'
    have hi : (Z t ^ 2 + -env "a") * (env "b" + 2 * (complexField E).root (env "c") 2 * Z t)⁻¹ = t := by
      simpa only [← sub_eq_add_neg] using hX
    have he : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" (Z t)) residual =
        (2 * (((complexField E).ext.fn "P" [t] * ((complexField E).ext.fn "Q" [t])⁻¹) * (complexPowers E).pow (B t) (env "p" + 2⁻¹))) * (D t)⁻¹ := by
      simp [residual, integrand, quadraticExpr, shift, den, inverse, a, b, c, weight, p, x, root, add, sub, mul, div,
        WrittenConic.sq, evalWithPowers, evalArgumentsWithPowers, L.pow.pow_two, L.pow.pow_neg_one, hi, B, D, ρ]
    rw [he] at hΦ'
    have hSrc : evalWithPowers (complexField E) (complexPowers E) (Function.update env "x" t) (integrand x p) =
        ((complexField E).ext.fn "P" [t] * ((complexField E).ext.fn "Q" [t])⁻¹) * ((complexPowers E).pow (B t) (env "p" + 2⁻¹) / Y t) := by
      simp [integrand, quadraticExpr, a, b, c, weight, p, x, add, mul, div, WrittenConic.sq, evalWithPowers, evalArgumentsWithPowers, L.pow.pow_neg_one, L.pow.pow_two, hPow, B, Y]
    rw [hSrc]
    refine ((hΦ'.comp t hZ.hasDerivAt).congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
    · have hk : 2 * ((D t)⁻¹ * Z') = (Y t)⁻¹ := by
        have hy : Y t ≠ 0 := hY
        apply (mul_right_cancel₀ hy)
        change 2 * (Y t * (D t)⁻¹ * Z') = 1 at hkey
        rw [inv_mul_cancel₀ hy, ← hkey]
        ring
      change _ * Z' = _
      rw [div_eq_mul_inv, ← hk]
      ring
    · simp [Function.comp_apply, evalWithPowers, assignmentWithSubstitutedIntegralValuesWithPowers, hEvalZ]

end OSR.RubiExtension.Trinomials.LinearQuadraticConic

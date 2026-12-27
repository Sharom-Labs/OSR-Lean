module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Rubi.Chapter01.Section01_03_02.StatedRules001To015
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Topology.Algebra.Polynomial
import OSR.FractionalPower.PrincipalValues.Transfer
import OSR.FractionalPower.WithExt
import OSR.Toolkit.LinearCombinationPolynomials
import OSR.Toolkit.ReciprocalQuartic
import OSR.Toolkit.VariableExcludedPoints

@[expose] public section
noncomputable section

/-! # The reciprocal-coordinate quartic power of §1.3.2 #14 -/

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit OSR.Heads Polynomial Filter Topology

local notation "original" => rubi01_03_02Rule014PolynomialPowerSubstitution

def quarticReciprocalCoeff (n : ℤ) : Expr :=
  .bind ⟨"rubi1", "Coeff"⟩ "x" (.args [.fn "P4" (.args [.var "x"])]) (.args [.int n])

def quarticReciprocalDen (a b x : Expr) : Expr :=
  .app2 .sub b (.app2 .mul (.app2 .mul (.int 4) a) x)

def quarticReciprocalBaseExpr (a b c d e y : Expr) : Expr :=
  let mul := Expr.app2 .mul
  let add := Expr.app2 .add
  let sub := Expr.app2 .sub
  let pow := fun x (n : ℤ) => Expr.pow x (.int n)
  let C := Expr.int
  let k₀ := add (sub (add (mul (C (-3)) (pow b 4)) (mul (mul (mul (C 16) a) (pow b 2)) c))
    (mul (mul (mul (C 64) (pow a 2)) b) d)) (mul (mul (C 256) (pow a 3)) e)
  let k₂ := mul (mul (C 32) (pow a 2)) (sub (mul (C 3) (pow b 2)) (mul (mul (C 8) a) c))
  let k₄ := mul (C 256) (pow a 4)
  .app2 .div (mul a (add (sub k₀ (mul k₂ (pow y 2))) (mul k₄ (pow y 4)))) (pow (quarticReciprocalDen a b y) 4)

def quarticReciprocalSubst : Expr :=
  .app2 .add (.app2 .div (quarticReciprocalCoeff 1) (.app2 .mul (.int 4) (quarticReciprocalCoeff 0)))
    (.app2 .div (.int 1) (.var "x"))

def quarticReciprocalIntegrand : Expr :=
  let c := quarticReciprocalCoeff
  let x := Expr.var "x"
  .app2 .div (.pow (quarticReciprocalBaseExpr (c 0) (c 1) (c 2) (c 3) (c 4) x) (.var "p"))
    (.pow (quarticReciprocalDen (c 0) (c 1) x) (.int 2))

/-- Keep the reciprocal coordinate but specify its pole at `x = 0`. -/
def rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero : CalculusRule :=
  let a := quarticReciprocalCoeff 0
  let x := Expr.var "x"
  { original with id := (original).id ++ "AwayFromZero"
                  excluded := [x]
                  result := .app2 .mul (.app2 .mul (.int (-16)) (.pow a (.int 2))) (.var "I1")
                  substs := [("I1", quarticReciprocalSubst)]
                  integrals := [("I1", quarticReciprocalIntegrand)] }

def rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads : List HeadSemantics := rubi01_03_02Rule014PolynomialPowerSubstitution.heads

section Read
variable {K : Type} [NontriviallyNormedField K] [CharZero K]
variable {I : FieldInterpretation K} {P : PowerExtension I}

private def quarticFn (I : FieldInterpretation K) : PartialFunction K :=
  ⟨fun t => I.ext.fn "P4" [t], fun t => I.ext.fnDefined "P4" [t]⟩

private def quarticPolynomial (I : FieldInterpretation K) : K[X] :=
  polynomialOfFunction (quarticFn I).val

private theorem quartic_read_coeff (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (quarticFn I)) (n : ℕ) (v : String → K) :
    DefinedWithPowers I P v (quarticReciprocalCoeff n) ∧
      evalWithPowers I P v (quarticReciprocalCoeff n) = (quarticPolynomial I).coeff n := by
  have h := coefficient_head_eq_polynomial_coeff hC hf n rfl
  simpa [quarticReciprocalCoeff, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers,
    DefinedArgumentsWithPowers, DefinedSomewhere, evalBodies, evalBodiesAsFunctions, eval, evalArguments,
    Defined, DefinedArguments, quarticFn, polynomialCoefficient, quarticPolynomial] using
    And.intro (And.intro (show ∃ t, (quarticFn I).dom t from ⟨0, (hf.choose_spec 0).1⟩) h.1) h.2

private theorem quartic_read_guards (L : PowerDerivativeLaws I P) (v : String → K)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hc : ∀ c ∈ (original).conditions, ConditionHoldsWithPowers I P v c) :
    let q := quarticPolynomial I
    IsPolynomialFunction (quarticFn I) ∧ q.natDegree = 4 ∧ q.coeff 0 ≠ 0 ∧
      q.coeff 1 ^ 3 - 4 * q.coeff 0 * q.coeff 1 * q.coeff 2 + 8 * q.coeff 0 ^ 2 * q.coeff 3 = 0 := by
  have get (n : ℕ) (hn : n < (original).conditions.length) := hc (original).conditions[n] (List.getElem_mem hn)
  have hp := get 0 (by decide)
  have hx := get 1 (by decide)
  have ha := get 5 (by decide)
  have he := get 7 (by decide)
  simp only [rubi01_03_02Rule014PolynomialPowerSubstitution, List.getElem_cons_succ, List.getElem_cons_zero] at hp hx ha he
  have hf : IsPolynomialFunction (quarticFn I) := by
    apply (hP [quarticFn I] []).1
    simpa [isPolynomial, quarticFn, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers,
      DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers] using hp.2.2
  have hn : (quarticPolynomial I).natDegree = 4 := natDegree_eq_of_exponent_head_eq hX 4 (by simpa [polynomialDegree, quarticFn, evalWithPowers, evalBodies, evalArguments, eval,
      evalArgumentsWithPowers] using hx.2.2)
  have co (n : ℕ) := (quartic_read_coeff (P := P) hC hf n v).2
  have ha' : evalWithPowers I P v (quarticReciprocalCoeff 0) ≠ 0 := by
    simpa only [quarticReciprocalCoeff, evalWithPowers, Int.cast_zero] using ha.2.2
  have he' : P.pow (evalWithPowers I P v (quarticReciprocalCoeff 1)) 3 +
      (-1 * 4 * evalWithPowers I P v (quarticReciprocalCoeff 0) * evalWithPowers I P v (quarticReciprocalCoeff 1) *
        evalWithPowers I P v (quarticReciprocalCoeff 2)) +
      8 * P.pow (evalWithPowers I P v (quarticReciprocalCoeff 0)) 2 *
        evalWithPowers I P v (quarticReciprocalCoeff 3) = 0 := by simpa only [quarticReciprocalCoeff, evalWithPowers, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] using he.2.2
  have c0 : evalWithPowers I P v (quarticReciprocalCoeff 0) = (quarticPolynomial I).coeff 0 := co 0
  have c1 : evalWithPowers I P v (quarticReciprocalCoeff 1) = (quarticPolynomial I).coeff 1 := co 1
  have c2 : evalWithPowers I P v (quarticReciprocalCoeff 2) = (quarticPolynomial I).coeff 2 := co 2
  have c3 : evalWithPowers I P v (quarticReciprocalCoeff 3) = (quarticPolynomial I).coeff 3 := co 3
  simp only [c0, c1, c2, c3, L.pow_two, show ∀ u : K, P.pow u 3 = u ^ 3 from fun u => by simpa using L.pow_int u 3] at ha' he'
  exact ⟨hf, hn, ha', by linear_combination he'⟩

private theorem quartic_has_coefficients (hf : IsPolynomialFunction (quarticFn I))
    (hn : (quarticPolynomial I).natDegree = 4) (x : K) :
    let q := quarticPolynomial I
    (quarticFn I).val x = q.coeff 0 + q.coeff 1 * x + q.coeff 2 * x ^ 2 + q.coeff 3 * x ^ 3 + q.coeff 4 * x ^ 4 := by
  let q := quarticPolynomial I
  change (quarticFn I).val x = _
  rw [← polynomialOfFunction_eval hf]
  change q.eval x = _
  rw [eval_eq_sum_range' (show q.natDegree < 5 by change (quarticPolynomial I).natDegree < 5; omega)]
  simp [Finset.sum_range_succ, q]

private theorem quartic_read_subst (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (quarticFn I)) (ha : (quarticPolynomial I).coeff 0 ≠ 0)
    (v : String → K) (x : K) :
    let u := Function.update v "x" x
    let q := quarticPolynomial I
    (x ≠ 0 → DefinedWithPowers I P u quarticReciprocalSubst) ∧
      evalWithPowers I P u quarticReciprocalSubst = q.coeff 1 / (4 * q.coeff 0) + x⁻¹ := by
  have c0 : DefinedWithPowers I P (Function.update v "x" x) (quarticReciprocalCoeff 0) ∧
      evalWithPowers I P (Function.update v "x" x) (quarticReciprocalCoeff 0) = (quarticPolynomial I).coeff 0 :=
    quartic_read_coeff hC hf 0 _
  have c1 : DefinedWithPowers I P (Function.update v "x" x) (quarticReciprocalCoeff 1) ∧
      evalWithPowers I P (Function.update v "x" x) (quarticReciprocalCoeff 1) = (quarticPolynomial I).coeff 1 :=
    quartic_read_coeff hC hf 1 _
  refine ⟨fun hx => ⟨⟨c1.1, ⟨trivial, c0.1⟩, ?_⟩, ⟨trivial, trivial, ?_⟩⟩, ?_⟩
  · simpa only [evalWithPowers, c0.2, Int.cast_ofNat] using mul_ne_zero (by norm_num : (4 : K) ≠ 0) ha
  · simpa only [evalWithPowers, Function.update_self] using hx
  · simp only [quarticReciprocalSubst, evalWithPowers, c0.2, c1.2, Int.cast_ofNat, Int.cast_one,
      Function.update_self, one_div]

private theorem quartic_read_integrand (L : PowerDerivativeLaws I P)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hf : IsPolynomialFunction (quarticFn I)) (hn : (quarticPolynomial I).natDegree = 4)
    (v : String → K) {x : K} (hx : x ≠ 0) (ha : (quarticPolynomial I).coeff 0 ≠ 0)
    (hd : let q := quarticPolynomial I; q.coeff 1 ^ 3 - 4 * q.coeff 0 * q.coeff 1 * q.coeff 2 +
      8 * q.coeff 0 ^ 2 * q.coeff 3 = 0) (hp : P.powDefined ((quarticFn I).val x) (v "p")) :
    let q := quarticPolynomial I
    let y := q.coeff 1 / (4 * q.coeff 0) + x⁻¹
    let u := Function.update v "x" y
    DefinedWithPowers I P u quarticReciprocalIntegrand ∧
      evalWithPowers I P u quarticReciprocalIntegrand = P.pow ((quarticFn I).val x) (v "p") / (q.coeff 1 - 4 * q.coeff 0 * y) ^ 2 := by
  dsimp only
  let q := quarticPolynomial I
  let y := q.coeff 1 / (4 * q.coeff 0) + x⁻¹
  let u := Function.update v "x" y
  let c := quarticReciprocalCoeff
  let a := q.coeff 0
  let b := q.coeff 1
  have co : ∀ n : ℕ, DefinedWithPowers I P u (c n) ∧ evalWithPowers I P u (c n) = q.coeff n :=
    fun n => quartic_read_coeff hC hf n u
  have c0 : DefinedWithPowers I P u (c 0) ∧ evalWithPowers I P u (c 0) = a := co 0
  have c1 : DefinedWithPowers I P u (c 1) ∧ evalWithPowers I P u (c 1) = b := co 1
  have c2 : DefinedWithPowers I P u (c 2) ∧ evalWithPowers I P u (c 2) = q.coeff 2 := co 2
  have c3 : DefinedWithPowers I P u (c 3) ∧ evalWithPowers I P u (c 3) = q.coeff 3 := co 3
  have c4 : DefinedWithPowers I P u (c 4) ∧ evalWithPowers I P u (c 4) = q.coeff 4 := co 4
  have pow3 (z : K) : P.pow z 3 = z ^ 3 := by simpa using L.pow_int z 3
  have pow4 (z : K) : P.pow z 4 = z ^ 4 := by simpa using L.pow_int z 4
  have den : b - 4 * a * y ≠ 0 := by
    rw [quartic_reciprocal_denominator ha hx]
    exact div_ne_zero (mul_ne_zero (by norm_num) ha) hx
  have d2 (z : K) : (∃ n : ℤ, I.toInt? 2 = some n ∧ (n < 0 → z ≠ 0)) :=
    ⟨2, by simp, by norm_num⟩
  have d3 (z : K) : (∃ n : ℤ, I.toInt? 3 = some n ∧ (n < 0 → z ≠ 0)) :=
    ⟨3, by simp, by norm_num⟩
  have d4 (z : K) : (∃ n : ℤ, I.toInt? 4 = some n ∧ (n < 0 → z ≠ 0)) :=
    ⟨4, by simp, by norm_num⟩
  have d4' : (b - 4 * a * y) ^ 4 ≠ 0 := pow_ne_zero _ den
  have d2' : (b - 4 * a * y) ^ 2 ≠ 0 := pow_ne_zero _ den
  have base : quarticReciprocalBase a b (q.coeff 2) (q.coeff 3) (q.coeff 4) y = (quarticFn I).val x :=
    (quartic_reciprocal_base ha hx hd).trans (quartic_has_coefficients hf hn x).symm
  change DefinedWithPowers I P u quarticReciprocalIntegrand ∧
    evalWithPowers I P u quarticReciprocalIntegrand = P.pow ((quarticFn I).val x) (v "p") / (b - 4 * a * y) ^ 2
  have ux : u "x" = y := Function.update_self ..
  have up : u "p" = v "p" := Function.update_of_ne (by decide) ..
  simp only [quarticReciprocalIntegrand, ← show c = quarticReciprocalCoeff from rfl]
  simp only [quarticReciprocalBaseExpr, quarticReciprocalDen, DefinedWithPowers, evalWithPowers,
    c0.1, c1.1, c2.1, c3.1, c4.1, c0.2, c1.2, c2.2, c3.2, c4.2, Int.cast_ofNat, Int.cast_neg,
    L.pow_two, pow3, pow4, d2, d3, d4, d2', d4', Expr.closed, Bool.true_eq, Bool.false_eq_true, true_and, false_and, true_or, false_or,
    ux, up]
  change (((b - 4 * a * y) ^ 4 ≠ 0 ∧
    P.powDefined (quarticReciprocalBase a b (q.coeff 2) (q.coeff 3) (q.coeff 4) y) (v "p")) ∧
    (b - 4 * a * y) ^ 2 ≠ 0) ∧
    P.pow (quarticReciprocalBase a b (q.coeff 2) (q.coeff 3) (q.coeff 4) y) (v "p") / _ = _
  rw [base]
  exact ⟨⟨⟨d4', hp⟩, d2'⟩, rfl⟩


local notation "reciprocalRule" => rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero

private theorem quartic_reciprocal_holds [CompleteSpace K] (L : PowerDerivativeLaws I P)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) :
    (reciprocalRule).HoldsAwayFromExcludedPointsWithPowers I P := by
  refine ⟨excludedPointsAreIsolated_var, ?_⟩
  change SubstitutionHoldsForAllExponents I P "x" (original).conditions
    (undefinedAtZerosOf (original).body [.var "x"]) (reciprocalRule).result
    [("I1", quarticReciprocalIntegrand)] [("I1", quarticReciprocalSubst)]
  intro v hc t ht
  obtain ⟨hf, hn, ha, hd⟩ := quartic_read_guards L v hP hC hX hc
  let q := quarticPolynomial I
  let a := q.coeff 0
  let b := q.coeff 1
  let y := fun x : K => b / (4 * a) + x⁻¹
  have read_source := ht.mono fun x hx => by
    have h := (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).1 hx
    have hxn : x ≠ 0 := by
      simpa only [evalWithPowers, Function.update_self] using (h.2 (.var "x") (by simp)).2
    have hpot : P.powDefined ((quarticFn I).val x) (v "p") := by
      have hpow := h.1.2.2
      have he : evalWithPowers I P (Function.update v "x" x) (.fn "P4" (.args [.var "x"])) = (quarticFn I).val x := by
        simp [evalWithPowers, evalArgumentsWithPowers, quarticFn]
      simp only [Expr.closed, Bool.false_eq_true, false_and, false_or, he,
        evalWithPowers, Function.update_of_ne (by decide : "p" ≠ "x")] at hpow
      exact hpow
    exact And.intro hxn hpot
  have htn := read_source.self_of_nhds.1
  have hY : HasStrictDerivAt y (-(t ^ 2)⁻¹) t := hasStrictDerivAt_quartic_reciprocal_coord _ htn
  have hyread (x : K) :
      substitutedValueAtWithPowers I P v [("I1", quarticReciprocalSubst)] "x" "I1" x = y x :=
    (quartic_read_subst (P := P) hC hf ha v x).2
  have hsub := read_source.mono fun x hx => (quartic_read_subst (P := P) hC hf ha v x).1 hx.1
  have hpow := read_source.mono fun x hx => quartic_read_integrand L hC hf hn v hx.1 ha hd hx.2
  have deriv_ne : -(t ^ 2)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 htn))
  refine ⟨fun i hi => ?_, fun Φ hΦ => ?_⟩
  · rcases List.mem_singleton.1 hi with rfl
    refine ⟨hsub.mono (fun _ hs g hg => ?_), ?_⟩
    · have : quarticReciprocalSubst = g := by simpa using hg
      rwa [← this]
    · rw [hyread, ← hY.map_nhds_eq deriv_ne]
      exact hpow.mono fun _ h => h.1
  · have hr (x : K) :
        let u := assignmentWithSubstitutedIntegralValuesWithPowers I P v ["I1"]
          [("I1", quarticReciprocalSubst)] Φ "x" x
        DefinedWithPowers I P u (reciprocalRule).result ∧
          evalWithPowers I P u (reciprocalRule).result = (-16 * a ^ 2) * Φ "I1" (y x) := by
      intro u
      have ca : DefinedWithPowers I P u (quarticReciprocalCoeff 0) ∧
          evalWithPowers I P u (quarticReciprocalCoeff 0) = a := quartic_read_coeff hC hf 0 u
      refine ⟨⟨⟨trivial, ca.1, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], by norm_num⟩⟩, trivial⟩, ?_⟩
      simp only [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero, evalWithPowers, ca.2,
        Int.cast_ofNat, Int.cast_neg, L.pow_two]
      have hi : u "I1" = Φ "I1" (y x) := by
        simp only [u, assignmentWithSubstitutedIntegralValuesWithPowers, Function.update_of_ne (by decide : "I1" ≠ "x"),
          List.mem_cons_self, ite_true, hyread]
      rw [hi]
    refine ⟨.of_forall fun x => (hr x).1, ?_⟩
    have H := hΦ ("I1", quarticReciprocalIntegrand) (List.mem_cons_self ..)
    change HasDerivAt (Φ "I1") _ (substitutedValueAtWithPowers I P v [("I1", quarticReciprocalSubst)] "x" "I1" t) at H
    rw [hyread, hpow.self_of_nhds.2] at H
    refine (((H.comp t hY.hasDerivAt).const_mul (-16 * a ^ 2)).congr_deriv ?_).congr_of_eventuallyEq
      (.of_forall fun x => (hr x).2)
    rw [evalWithPowers_excludedExpressionsNonzero]
    change (-16 * a ^ 2) * ((P.pow ((quarticFn I).val t) (v "p") / (b - 4 * a * y t) ^ 2) * (-(t ^ 2)⁻¹)) =
      P.pow ((quarticFn I).val t) (v "p")
    calc
      _ = P.pow ((quarticFn I).val t) (v "p") *
          ((-16 * a ^ 2) * ((b - 4 * a * y t) ^ 2)⁻¹ * (-(t ^ 2)⁻¹)) := by rw [div_eq_mul_inv]; ring
      _ = _ := by rw [quartic_reciprocal_jacobian ha htn, mul_one]

end Read

theorem rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_real :
    rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads, isPolynomial, polynomialCoefficient, polynomialDegree], ?_⟩
  intro E hE
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact quartic_reciprocal_holds (PowerDerivativeLaws.realWithHeads E) hP hC hX

theorem rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_off_all_cuts :
    rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.HoldsOffAllCutsWithHeads
      rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads, isPolynomial, polynomialCoefficient, polynomialDegree], ?_⟩
  intro E hE
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads,
    rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact quartic_reciprocal_holds (PowerDerivativeLaws.complexWithHeads E) hP hC hX

theorem rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_complex :
    rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.HoldsForAllExponentsWithHeads
      rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads .complex := .of_off_all_cuts (by decide) rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_off_all_cuts

section Sample
local notation "reciprocalRule" => rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero
variable {K : Type} [NontriviallyNormedField K] [CharZero K]

private def reciprocalSamplePoly : K[X] :=
  monomial 0 1 + monomial 1 4 + monomial 2 4 + monomial 4 1

private def reciprocalSampleHead (E : HeadInterpretation K) : HeadInterpretation K :=
  { E with fn := fun _ xs => reciprocalSamplePoly.eval (xs.headD 0)
           fnDefined := fun _ _ => True }

omit [CharZero K] in
private theorem reciprocal_sample_admits (E : HeadInterpretation K) (D : HeadSemantics → Option (HeadMeaning K))
    (hs : List HeadSemantics) (hE : E.Admits D hs) : (reciprocalSampleHead E).Admits D hs := by
  intro h hm m he
  cases m <;> exact hE h hm _ he

omit [CharZero K] in
private theorem reciprocal_sample_polynomial {I : FieldInterpretation K} (E : HeadInterpretation K)
    (hI : I.ext = reciprocalSampleHead E) : IsPolynomialFunction (quarticFn I) ∧
      quarticPolynomial I = reciprocalSamplePoly := by
  have he (x : K) : (quarticFn I).val x = reciprocalSamplePoly.eval x := by simp [quarticFn, hI, reciprocalSampleHead]
  exact ⟨⟨reciprocalSamplePoly, fun x => ⟨by simp [quarticFn, hI, reciprocalSampleHead], he x⟩⟩,
    polynomialOfFunction_eq he⟩

private theorem reciprocal_sample_degree : (reciprocalSamplePoly : K[X]).natDegree = 4 := by
  have h4 : (monomial 4 (1 : K)).natDegree = 4 := natDegree_monomial_eq _ one_ne_zero
  have h : (monomial 0 (1 : K) + monomial 1 4 + monomial 2 4).natDegree ≤ 2 := by
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_ <;>
      exact (natDegree_monomial_le _).trans (by decide)
  unfold reciprocalSamplePoly
  rw [natDegree_add_eq_right_of_natDegree_lt (by omega)]
  exact h4

private theorem reciprocal_sample_guards {I : FieldInterpretation K} {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (E : HeadInterpretation K) (hI : I.ext = reciprocalSampleHead E)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning)
    (hlt : I.lt (-1) 0) :
    ∀ c ∈ (original).conditions, ConditionHoldsWithPowers I P (fun _ => -1) c := by
  obtain ⟨hf, hq⟩ := reciprocal_sample_polynomial E hI
  have degree : (quarticPolynomial I).natDegree = 4 := hq ▸ reciprocal_sample_degree
  have hpred := (hP [quarticFn I] []).2 hf
  have hdeg := exponent_head_eq_natDegree hX (quarticFn I)
  change _ = ((quarticPolynomial I).natDegree : K) at hdeg
  rw [degree] at hdeg
  have hd : I.ext.bindDefined polynomialDegree.sym [quarticFn I] [] :=
    (hX.2 _ _).2 ⟨hf, by change quarticPolynomial I ≠ 0; intro h; rw [h, natDegree_zero] at degree; omega⟩
  have co (n : ℕ) := quartic_read_coeff (P := P) hC hf n (fun _ => -1)
  have c0 : DefinedWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 0) ∧
      evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 0) = 1 := by
    have h := co 0
    simp only [hq, reciprocalSamplePoly, coeff_add, coeff_monomial, Finsupp.single_apply] at h
    norm_num at h
    exact h
  have c1 : DefinedWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 1) ∧
      evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 1) = 4 := by
    have h := co 1
    simp only [hq, reciprocalSamplePoly, coeff_add, coeff_monomial, Finsupp.single_apply] at h
    norm_num at h
    exact h
  have c2 : DefinedWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 2) ∧
      evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 2) = 4 := by
    have h := co 2
    simp only [hq, reciprocalSamplePoly, coeff_add, coeff_monomial, Finsupp.single_apply] at h
    norm_num at h
    exact h
  have c3 : DefinedWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 3) ∧
      evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 3) = 0 := by
    have h := co 3
    simp only [hq, reciprocalSamplePoly, coeff_add, coeff_monomial, Finsupp.single_apply] at h
    norm_num at h
    exact h
  have c4 : DefinedWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 4) ∧
      evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 4) = 1 := by
    have h := co 4
    simp only [hq, reciprocalSamplePoly, coeff_add, coeff_monomial, Finsupp.single_apply] at h
    norm_num at h
    exact h
  intro c hc
  simp only [rubi01_03_02Rule014PolynomialPowerSubstitution, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨trivial, ⟨⟨0, by simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers,
      evalWithPowers, hI, reciprocalSampleHead]⟩, trivial⟩, by
      simpa [isPolynomial, quarticFn, evalBodiesAsFunctionsWithPowers, evalArgumentsWithPowers,
        DefinedWithPowers, DefinedArgumentsWithPowers, evalWithPowers] using hpred⟩
  · refine ⟨?_, trivial, ?_⟩
    · simp [DefinedWithPowers, DefinedSomewhere, Defined, DefinedArguments, eval, evalArguments,
        polynomialDegree, quarticFn, evalBodiesAsFunctions, evalArgumentsWithPowers, hI, reciprocalSampleHead] at hd ⊢
      exact ⟨trivial, hd⟩
    · simpa [polynomialDegree, quarticFn, evalWithPowers, evalBodies, evalArguments, eval, evalArgumentsWithPowers] using hdeg
  · exact ⟨c4.1, trivial, by rw [show evalWithPowers I P (fun _ => -1) (.int 0) = 0 by simp [evalWithPowers]]; change evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 4) ≠ 0; rw [c4.2]; exact one_ne_zero⟩
  · refine ⟨⟨trivial, trivial⟩, -2, ?_⟩
    simp [evalWithPowers, show (2 : K) * -1 = -2 by ring]
  · exact .inr ⟨trivial, trivial, .inl (by simpa [evalWithPowers] using hlt)⟩
  · exact ⟨c0.1, trivial, by rw [show evalWithPowers I P (fun _ => -1) (.int 0) = 0 by simp [evalWithPowers]]; change evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 0) ≠ 0; rw [c0.2]; exact one_ne_zero⟩
  · exact ⟨c1.1, trivial, by rw [show evalWithPowers I P (fun _ => -1) (.int 0) = 0 by simp [evalWithPowers]]; change evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 1) ≠ 0; rw [c1.2]; norm_num⟩
  · have d2 : DefinedWithPowers I P (fun _ => -1) (.pow (quarticReciprocalCoeff 0) (.int 2)) :=
      ⟨c0.1, trivial, .inl ⟨rfl, 2, by simp [evalWithPowers], by norm_num⟩⟩
    have d3 : DefinedWithPowers I P (fun _ => -1) (.pow (quarticReciprocalCoeff 1) (.int 3)) :=
      ⟨c1.1, trivial, .inl ⟨rfl, 3, by simp [evalWithPowers], by norm_num⟩⟩
    refine ⟨⟨⟨d3, ⟨⟨⟨⟨trivial, trivial⟩, c0.1⟩, c1.1⟩, c2.1⟩⟩, ⟨⟨trivial, d2⟩, c3.1⟩⟩, trivial, ?_⟩
    have h : P.pow (evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 1)) 3 +
        (-1 * 4 * evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 0) *
          evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 1) *
          evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 2)) +
        8 * P.pow (evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 0)) 2 *
          evalWithPowers I P (fun _ => -1) (quarticReciprocalCoeff 3) = 0 := by
      rw [c0.2, c1.2, c2.2, c3.2, L.pow_two, show P.pow 4 3 = (4 : K) ^ 3 by simpa using L.pow_int 4 3]
      norm_num
    simpa only [quarticReciprocalCoeff, evalWithPowers, Int.cast_zero, Int.cast_ofNat, Int.cast_neg, Int.cast_one] using h
  · exact ⟨trivial, trivial, by simp [evalWithPowers]⟩


omit [CharZero K] in
private theorem reciprocal_sample_body {I : FieldInterpretation K} {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (E : HeadInterpretation K) (hI : I.ext = reciprocalSampleHead E) (t : K)
    (ht : reciprocalSamplePoly.eval t ≠ 0) :
    ∀ᶠ x in 𝓝 t, DefinedWithPowers I P (Function.update (fun _ => -1) "x" x) (original).body := by
  have hC : Continuous (fun x : K => reciprocalSamplePoly.eval x) := Polynomial.continuous _
  filter_upwards [hC.continuousAt.eventually_ne ht] with x hx
  have hread : evalWithPowers I P (Function.update (fun _ => -1) "x" x)
      (.fn "P4" (.args [.var "x"])) = reciprocalSamplePoly.eval x := by
    simp [evalWithPowers, hI, reciprocalSampleHead, evalArgumentsWithPowers]
  refine ⟨?_, trivial, .inr ?_⟩
  · simp [DefinedWithPowers, DefinedArgumentsWithPowers, evalArgumentsWithPowers, hI, reciprocalSampleHead]
  · change P.powDefined (evalWithPowers I P (Function.update (fun _ => -1) "x" x)
      (.fn "P4" (.args [.var "x"]))) (Function.update (fun _ => (-1 : K)) "x" x "p")
    rw [hread, Function.update_of_ne (by decide : "p" ≠ "x")]
    simpa only [Int.cast_neg, Int.cast_one] using L.int_defined (reciprocalSamplePoly.eval x) (-1) hx


private theorem reciprocal_sample_zero : (reciprocalSamplePoly : K[X]).eval 0 ≠ 0 := by
  norm_num [reciprocalSamplePoly, eval_monomial]

private theorem reciprocal_sample_one : (reciprocalSamplePoly : K[X]).eval 1 ≠ 0 := by
  norm_num [reciprocalSamplePoly, eval_monomial]

private theorem reciprocal_sample_applies {I : FieldInterpretation K} {P : PowerExtension I}
    (L : PowerDerivativeLaws I P) (E : HeadInterpretation K) (hI : I.ext = reciprocalSampleHead E)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hlt : I.lt (-1) 0) :
    (∀ c ∈ (reciprocalRule).conditions, ConditionHoldsWithPowers I P (fun _ => -1) c) ∧
      ∀ᶠ x in 𝓝 (1 : K), DefinedWithPowers I P (Function.update (fun _ => -1) "x" x)
        (undefinedAtZerosOf (reciprocalRule).body (reciprocalRule).excluded) := by
  refine ⟨reciprocal_sample_guards L E hI hP hC hX hlt, ?_⟩
  filter_upwards [reciprocal_sample_body L E hI 1 reciprocal_sample_one,
    isOpen_ne.mem_nhds (one_ne_zero : (1 : K) ≠ 0)] with x hx hn
  refine (definedWithPowers_excludedExpressionsNonzero _ _ _ _ _).2 ⟨hx, fun e he => ?_⟩
  have : e = .var "x" := List.mem_singleton.1 he
  subst e
  exact ⟨trivial, by simpa only [evalWithPowers, Function.update_self] using hn⟩

private theorem reciprocal_sample_refutes {I : FieldInterpretation K} {P : PowerExtension I}
    (L : InterpretationLaws I P) (E : HeadInterpretation K) (hI : I.ext = reciprocalSampleHead E)
    (hP : I.ext.GivesMeaning isPolynomial.sym isPolynomialMeaning)
    (hC : I.ext.GivesMeaning polynomialCoefficient.sym polynomialCoefficientMeaning)
    (hX : I.ext.GivesMeaning polynomialDegree.sym polynomialDegreeMeaning) (hlt : I.lt (-1) 0) :
    ¬ (original).HoldsAwayFromExcludedPointsWithPowers I P := by
  intro HH
  have H := (HH (fun _ => -1) (reciprocal_sample_guards L.pow E hI hP hC hX hlt) 0
    (reciprocal_sample_body L.pow E hI 0 reciprocal_sample_zero)).1
  let i := (original).integrals[0]'(by decide)
  let g := ((original).substs[0]'(by decide)).2
  have hg := (H i (List.getElem_mem (by decide))).1.self_of_nhds g rfl
  have bad := hg.2.2.2.2
  have hbad : (∃ n : ℤ, I.toInt? (-1) = some n ∧ (n < 0 → (0 : K) ≠ 0)) ∨ P.powDefined 0 (-1) := by
    simpa only [rubi01_03_02Rule014PolynomialPowerSubstitution, evalWithPowers, Function.update_self,
      Int.cast_neg, Int.cast_one, Expr.closed, Bool.true_eq, true_and] using bad
  rcases hbad with ⟨n, hn, hne⟩ | hp
  · rw [toInt?_neg_one] at hn
    simp only [Option.some.injEq] at hn
    exact hne (by omega) rfl
  · exact L.pow.ne_zero _ _ hp rfl

end Sample

private theorem reciprocal_sample_real_heads (E : HeadInterpretation ℝ)
    (hE : E.Admits HeadSemantics.real rubi01_03_02Rule014PolynomialPowerSubstitution.heads) :
    let S := reciprocalSampleHead E
    S.Admits HeadSemantics.real rubi01_03_02Rule014PolynomialPowerSubstitution.heads ∧
      (∀ c ∈ (original).conditions, ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation S) (PowerExtension.realWithHeads S) (fun _ => -1) c) := by
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact ⟨reciprocal_sample_admits E _ _ hE,
    reciprocal_sample_guards (PowerDerivativeLaws.realWithHeads _) E rfl hP hC hX
      (by norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation])⟩

/-- At `x=0`, `P4=1+4*x+4*x²+x⁴` and `p=-1`, the original reciprocal coordinate has a pole. -/
theorem rubi01_03_02Rule014PolynomialPowerSubstitution_not_holds_real :
    ¬ rubi01_03_02Rule014PolynomialPowerSubstitution.HoldsForAllExponentsWithHeads rubi01_03_02Rule014PolynomialPowerSubstitution.heads .real := by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact reciprocal_sample_refutes (InterpretationLaws.realWithHeads _) E rfl hP hC hX
    (by norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation])
    (h.2 _ (reciprocal_sample_real_heads E hE).1)

theorem rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_applies_real :
    ∃ S : HeadInterpretation ℝ, S.Admits HeadSemantics.real rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads ∧
      ∃ v : String → ℝ, (∀ c ∈ rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.real.withHeadInterpretation S) (PowerExtension.realWithHeads S) v c) ∧
      ∀ᶠ x in 𝓝 (1 : ℝ), DefinedWithPowers (FieldInterpretation.real.withHeadInterpretation S) (PowerExtension.realWithHeads S) (Function.update v "x" x)
        (undefinedAtZerosOf rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.body rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.excluded) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_real.1
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact ⟨reciprocalSampleHead E, (reciprocal_sample_real_heads E hE).1, fun _ => -1,
    reciprocal_sample_applies (PowerDerivativeLaws.realWithHeads _) E rfl hP hC hX
      (by norm_num [FieldInterpretation.real, FieldInterpretation.withHeadInterpretation])⟩

private theorem reciprocal_sample_complex_heads (E : HeadInterpretation ℂ)
    (hE : E.Admits HeadSemantics.complex rubi01_03_02Rule014PolynomialPowerSubstitution.heads) :
    let S := reciprocalSampleHead E
    S.Admits HeadSemantics.complex rubi01_03_02Rule014PolynomialPowerSubstitution.heads ∧
      (∀ c ∈ (original).conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation S) (PowerExtension.complexWithHeads S) (fun _ => -1) c) := by
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact ⟨reciprocal_sample_admits E _ _ hE,
    reciprocal_sample_guards (PowerDerivativeLaws.complexWithHeads _) E rfl hP hC hX
      (by norm_num [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation])⟩

/-- At `x=0`, `P4=1+4*x+4*x²+x⁴` and `p=-1`, the original reciprocal coordinate has a pole. -/
theorem rubi01_03_02Rule014PolynomialPowerSubstitution_not_holds_complex :
    ¬ rubi01_03_02Rule014PolynomialPowerSubstitution.HoldsForAllExponentsWithHeads rubi01_03_02Rule014PolynomialPowerSubstitution.heads .complex := OSR.Calculus.CalculusRule.HoldsForAllExponentsWithHeads.not_of_off_all_cuts (by decide) <| by
  intro h
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ h.1
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact reciprocal_sample_refutes (InterpretationLaws.complexWithHeads _) E rfl hP hC hX
    (by norm_num [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation])
    (h.2 _ (reciprocal_sample_complex_heads E hE).1)

theorem rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_applies_complex :
    ∃ S : HeadInterpretation ℂ, S.Admits HeadSemantics.complex rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads ∧
      ∃ v : String → ℂ, (∀ c ∈ rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.conditions,
        ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation S) (PowerExtension.complexWithHeads S) v c) ∧
      ∀ᶠ x in 𝓝 (1 : ℂ), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation S) (PowerExtension.complexWithHeads S) (Function.update v "x" x)
        (undefinedAtZerosOf rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.body rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.excluded) := by
  obtain ⟨E, hE⟩ := exists_admits_of_allHeadsHaveMeaning _ _ rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero_holds_off_all_cuts.1
  have hP := hE isPolynomial (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hC := hE polynomialCoefficient (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  have hX := hE polynomialDegree (by simp [rubi01_03_02Rule014PolynomialPowerSubstitutionAwayFromZero.heads, rubi01_03_02Rule014PolynomialPowerSubstitution.heads]) _ rfl
  exact ⟨reciprocalSampleHead E, (reciprocal_sample_complex_heads E hE).1, fun _ => -1,
    reciprocal_sample_applies (PowerDerivativeLaws.complexWithHeads _) E rfl hP hC hX
      (by norm_num [FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation])⟩

end OSR.Rubi

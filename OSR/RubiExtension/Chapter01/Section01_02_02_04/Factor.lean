module

public import OSR.FractionalPower.PrincipalValues.Statement
import OSR.FractionalPower.PrincipalValues.VaryingCuts
import OSR.Toolkit.AbsoluteFactors
import OSR.Toolkit.AbsoluteRatios
import OSR.Toolkit.FactoredSubstitution
import OSR.Toolkit.IntegerLiterals
import OSR.Toolkit.SquareRootCalc
import OSR.Toolkit.SubstitutionDomain
import OSR.Toolkit.SubstitutionPowers
public import OSR.Toolkit.VariantCoverage

@[expose] public section

namespace OSR.RubiExtension.Trinomials

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

namespace Written

def add (a b : Expr) : Expr := .app2 .add a b
def mul (a b : Expr) : Expr := .app2 .mul a b
def neg (a : Expr) : Expr := mul (.int (-1)) a
def sq (a : Expr) : Expr := .pow a (.int 2)
def root (a : Expr) : Expr := .app2 .root a (.int 2)
def x : Expr := .var "x"
def a : Expr := .var "a"
def b : Expr := .var "b"
def c : Expr := .var "c"
def discr : Expr := add (sq b) (neg (mul (mul (.int 4) a) c))
def quartic : Expr := add (add a (mul b (sq x))) (mul c (.pow x (.int 4)))
def weight : Expr := mul (.pow (mul (.var "f") x) (.var "m"))
  (.pow (add (.var "d") (mul (.var "e") (sq x))) (.var "q"))
def base (s : Expr) : Expr := add (add (mul (mul (.int 2) c) (sq x)) b) s
def pwr (v : Expr) : Expr := .pow v (.var "p")
def product (U V : Expr) : Expr := mul (pwr U) (pwr V)

def weightedVars := ["a", "b", "c", "d", "e", "f", "m", "p", "q"]

def written (id : String) (U V : Expr) (cs : List Condition) (cuts : List Expr)
    (carrier : Expr := weight) (vars : List String := weightedVars) (sectionId : String := "01_02_02_04") :
    CalculusRule where
  id := "integration.rubiExtension" ++ sectionId ++ "Factor" ++ id
  x := "x"
  shape := .antiderivRec
  body := mul carrier (pwr quartic)
  result := mul (mul (pwr quartic) (.pow (product U V) (.int (-1)))) (.var "I1")
  integrals := [("I1", mul carrier (product U V))]
  independent := vars
  conditions := .ne c (.int 0) :: cs
  offCutComplex := cuts
  priority := 100000
  description := "Factor a weighted even quartic before integrating the quadratic binomials"
  provenance := ⟨.derived, []⟩

/-- Take out the ratio of the original quartic power to the two positive powers of its
quadratic factors; that ratio is locally constant and retains the original real sign. -/
def realFor (carrier : Expr) (vars : List String) (sectionId : String) : CalculusRule :=
  written "Real" (.app1 .abs (base (root discr)))
    (.app1 .abs (base (neg (root discr)))) [.ge discr (.int 0)] [] carrier vars sectionId

/-- The multiplier is locally constant because the original power divided by the powers of the two absolute factors retains only their scaling and sign. -/
abbrev realRule : CalculusRule := realFor weight weightedVars "01_02_02_04"

def evenQuartic : Expr := add a (mul c (.pow x (.int 4)))
def evenDiscr : Expr := neg (mul (mul (.int 4) a) c)
def evenBase (s : Expr) : Expr := add (mul (mul (.int 2) c) (sq x)) s

def quarticFor (literal : Bool) : Expr := if literal then evenQuartic else quartic
def discrFor (literal : Bool) : Expr := if literal then evenDiscr else discr
def baseFor (literal : Bool) (shift : Expr) : Expr := if literal then evenBase shift else base shift

/-- The multiplier restores the scaling and phase of the unsplit power and is locally constant on the joint principal chart. -/
def complexShape (literal : Bool) (carrier : Expr) (vars : List String) (sectionId : String) : CalculusRule :=
  let Q := quarticFor literal
  let U := baseFor literal (root (discrFor literal))
  let V := baseFor literal (neg (root (discrFor literal)))
  let suffix := if literal then "BiquadraticFactorComplex" else "FactorComplex"
  { written "Complex" U V [] [U, V] carrier vars sectionId with
    id := "integration.rubiExtension" ++ sectionId ++ suffix
    body := mul carrier (pwr Q)
    result := mul (mul (pwr Q) (.pow (product U V) (.int (-1)))) (.var "I1") }

def complexFor (carrier : Expr) (vars : List String) (sectionId : String) : CalculusRule :=
  complexShape false carrier vars sectionId

/-- The multiplier is locally constant on the joint principal chart and restores the scaling and phase lost by distributing the original power. -/
abbrev complexRule : CalculusRule := complexFor weight weightedVars "01_02_02_04"

def complexEvenRule : CalculusRule :=
  complexShape true weight ["a", "c", "d", "e", "f", "m", "p", "q"] "01_02_02_04"

/-- An integer exponent distributes over the scaled product without any
phase multiplier or absolute-value bases. -/
def integerFor (suffix : String) (carrier : Expr) (names : List String) (sectionId : String) : CalculusRule :=
  { written suffix (base (root discr)) (base (neg (root discr)))
      [.ge discr (.int 0), .int (.var "p")] [] carrier names sectionId with
    result := mul (.pow (mul (.int 4) c) (neg (.var "p"))) (.var "I1") }

theorem scaled_factor {K : Type} [Field K] [CharZero K] {a b c s : K}
    (hc : c ≠ 0) (hs : s ^ 2 = b ^ 2 + -1 * (4 * a * c)) (x : K) :
    a + b * x ^ 2 + c * x ^ 4 = (4 * c)⁻¹ *
      ((2 * c * x ^ 2 + b + s) * (2 * c * x ^ 2 + b + -1 * s)) := by
  field_simp [hc]
  linear_combination hs

theorem integer_for_holds_real (suffix : String) (G : Expr) (names : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (integerFor suffix G names sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [integerFor, written, x, a, b, c, quartic, discr, base, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd, j, hj⟩ := hc
  have hj' : env "p" = (j : ℝ) := hj
  let Δ := env "b" ^ 2 + -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := ⟨intValue_real_two, hd.elim (fun h => le_of_lt h) (fun h => le_of_eq h.symm)⟩
  have hc₄ : 4 * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  refine ⟨(4 * env "c") ^ (-j), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + env "b" + s
  let V := 2 * env "c" * v ^ 2 + env "b" + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := scaled_factor hc ((SquareRootLaws.real E).sq Δ hs) v
  have hQ : P.powDefined Q (env "p") := hv.2
  have huv : U * V ≠ 0 := by
    intro hz
    exact L.pow.ne_zero _ _ hQ (by rw [eqQ, hz, mul_zero])
  have hU : P.powDefined U (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).1, j, hj'⟩
  have hV : P.powDefined V (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).2, j, hj'⟩
  have hn : -1 * env "p" = ((-j : ℤ) : ℝ) := by rw [hj', Int.cast_neg, neg_one_mul]
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inr ⟨hc₄, -j, hn⟩
  refine ⟨⟨hv.1, ⟨hs, hU⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change P.pow (4 * env "c") (-1 * env "p") = _
    rw [hn, show ∀ (v : ℝ) (k : ℤ), P.pow v k = v ^ k from fun v k => Real.rpow_intCast v k]
  · change (4 * env "c") ^ (-j) * (_ * (P.pow U (env "p") * P.pow V (env "p"))) =
      _ * P.pow Q (env "p")
    simp only [hj', show ∀ (v : ℝ) (k : ℤ), P.pow v k = v ^ k from fun v k => Real.rpow_intCast v k,
      eqQ, mul_zpow, inv_zpow, zpow_neg]
    ring

theorem integer_for_complex (E : HeadInterpretation ℂ) (suffix : String) (G : Expr)
    (names : List String) (sectionId : String) :
    let r := integerFor suffix G names sectionId
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [integerFor, written, x, a, b, c, quartic, discr, base, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd, j, hj⟩ := hc
  have hj' : env "p" = (j : ℂ) := hj
  let Δ := env "b" ^ 2 + -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := by
    refine ⟨intValue_complex_two, ?_⟩
    rcases hd with h | h
    · exact .inl (Complex.mem_slitPlane_iff.mpr (.inl h.2.2))
    · exact .inr h
  have hc₄ : 4 * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  refine ⟨(4 * env "c") ^ (-j), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + env "b" + s
  let V := 2 * env "c" * v ^ 2 + env "b" + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := scaled_factor hc ((SquareRootLaws.complex E).sq Δ hs) v
  have hQ : P.powDefined Q (env "p") := hv.2
  have huv : U * V ≠ 0 := by
    intro hz
    exact L.pow.ne_zero _ _ hQ (by rw [eqQ, hz, mul_zero])
  have hU : P.powDefined U (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).1, j, hj'⟩
  have hV : P.powDefined V (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).2, j, hj'⟩
  have hn : -1 * env "p" = ((-j : ℤ) : ℂ) := by rw [hj', Int.cast_neg, neg_one_mul]
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inr ⟨hc₄, -j, hn⟩
  refine ⟨⟨hv.1, ⟨hs, hU⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change P.pow (4 * env "c") (-1 * env "p") = _
    rw [hn, show ∀ (v : ℂ) (k : ℤ), P.pow v k = v ^ k from fun v k => Complex.cpow_intCast v k]
  · change (4 * env "c") ^ (-j) * (_ * (P.pow U (env "p") * P.pow V (env "p"))) =
      _ * P.pow Q (env "p")
    simp only [hj', show ∀ (v : ℂ) (k : ℤ), P.pow v k = v ^ k from fun v k => Complex.cpow_intCast v k,
      eqQ, mul_zpow, inv_zpow, zpow_neg]
    ring

def integerRealRule : CalculusRule := integerFor "IntegerReal" weight weightedVars "01_02_02_04"

theorem integerRealRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerRealRule .real :=
  integer_for_holds_real _ _ _ _

theorem integerRealRule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] integerRealRule .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => integer_for_complex E _ _ _ _⟩

/-- A nonnegative upper intercept makes that factor positive on the
positive source chart; the inverse scale to the quartic order does the rest. -/
def positiveRealFor (carrier : Expr) (names : List String) (sectionId : String) : CalculusRule :=
  let U := base (root discr)
  let V := base (neg (root discr))
  { written "PositiveReal" U V [] [] carrier names sectionId with
    conditions := [.gt c (.int 0), .ge (add b (root discr)) (.int 0)]
    result := mul (.pow (mul (.int 4) c) (neg (.var "p"))) (.var "I1") }

def reversedLower : Expr := add (add (mul (mul (.int (-2)) c) (sq x)) (neg b)) (root discr)

/-- For a negative leading coefficient, reverse the lower factor and use
`(-4*c)^(-p)` to restore the scale of the original power. -/
def negativeRealFor (carrier : Expr) (names : List String) (sectionId : String) : CalculusRule :=
  { written "NegativeReal" (base (root discr)) reversedLower [] [] carrier names sectionId with
    conditions := [.gt (.int 0) c, .ge discr (.int 0)]
    result := mul (.pow (mul (.int (-4)) c) (neg (.var "p"))) (.var "I1") }

private theorem direct_scaled_powers (E : HeadInterpretation ℝ) {S Q U V p : ℝ}
    (hS : 0 < S) (hQ : Q = S⁻¹ * (U * V)) (hp : (PowerExtension.realWithHeads E).powDefined Q p)
    (hU : 0 < Q → 0 < U) :
    let P := PowerExtension.realWithHeads E
    P.powDefined U p ∧ P.powDefined V p ∧ S ^ (-p) * (P.pow U p * P.pow V p) = P.pow Q p := by
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  have hUV₀ : U * V ≠ 0 := fun hz => L.pow.ne_zero _ _ hp (by rw [hQ, hz, mul_zero])
  rcases hp with h | ⟨_, n, rfl⟩
  · have hU' := hU h
    have huv : 0 < U * V := pos_of_mul_pos_right (hQ ▸ h) (inv_nonneg.2 hS.le)
    have hV := pos_of_mul_pos_right huv hU'.le
    refine ⟨.inl hU', .inl hV, ?_⟩
    change S ^ (-p) * (U ^ p * V ^ p) = Q ^ p
    rw [hQ, Real.mul_rpow (inv_nonneg.2 hS.le) huv.le, Real.mul_rpow hU'.le hV.le,
      Real.inv_rpow hS.le, Real.rpow_neg hS.le]
  · obtain ⟨hu, hv⟩ := mul_ne_zero_iff.1 hUV₀
    refine ⟨.inr ⟨hu, n, rfl⟩, .inr ⟨hv, n, rfl⟩, ?_⟩
    change S ^ (- (n : ℝ)) * (U ^ (n : ℝ) * V ^ (n : ℝ)) = Q ^ (n : ℝ)
    rw [← Int.cast_neg, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast, Real.rpow_intCast,
      hQ, mul_zpow, mul_zpow, inv_zpow, zpow_neg]

theorem positive_real_for_holds_real (G : Expr) (names : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (positiveRealFor G names sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [positiveRealFor, written, x, a, b, c, quartic, discr, base, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hs, hv⟩ := hc
  change 0 < env "c" at hc
  let Δ := env "b" ^ 2 + -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs' : I.rootDefined Δ 2 := hs
  have hc₄ : 0 < 4 * env "c" := mul_pos (by norm_num) hc
  have hU₀ : 0 ≤ env "b" + s := hv.elim le_of_lt (fun h => le_of_eq h.symm)
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inl hc₄
  refine ⟨(4 * env "c") ^ (-env "p"), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + env "b" + s
  let V := 2 * env "c" * v ^ 2 + env "b" + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := scaled_factor hc.ne' ((SquareRootLaws.real E).sq Δ hs') v
  have hU : 0 ≤ U := by
    dsimp only [U]
    linarith [mul_nonneg (show 0 ≤ 2 * env "c" by positivity) (sq_nonneg v)]
  obtain ⟨hu, hV, hEq⟩ := direct_scaled_powers E hc₄ eqQ hv.2 fun h =>
    lt_of_le_of_ne hU (fun hz => h.ne' (by rw [eqQ, ← hz, zero_mul, mul_zero]))
  refine ⟨⟨hv.1, ⟨hs', hu⟩, ⟨hs', hV⟩⟩, .inr hC, ?_, ?_⟩
  · change (4 * env "c") ^ (-1 * env "p") = _
    rw [neg_one_mul]
  · rw [← hEq]
    ring

theorem negative_real_for_holds_real (G : Expr) (names : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (negativeRealFor G names sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [negativeRealFor, reversedLower, written, x, a, b, c, quartic, discr, base, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd⟩ := hc
  change env "c" < 0 at hc
  let Δ := env "b" ^ 2 + -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := ⟨intValue_real_two, hd.elim le_of_lt (fun h => le_of_eq h.symm)⟩
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hc₄ : 0 < -4 * env "c" := mul_pos_of_neg_of_neg (by norm_num) hc
  have hC : P.powDefined (-4 * env "c") (-1 * env "p") := .inl hc₄
  refine ⟨(-4 * env "c") ^ (-env "p"), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "b" * v ^ 2 + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + env "b" + s
  let V := -2 * env "c" * v ^ 2 + -1 * env "b" + s
  have eqQ : Q = (-4 * env "c")⁻¹ * (U * V) := by
    unfold Q

    rw [scaled_factor hc.ne ((SquareRootLaws.real E).sq Δ hs) v]
    have h₄ : (-4 * env "c")⁻¹ = -((4 * env "c")⁻¹) := by rw [neg_mul, inv_neg]
    rw [h₄]
    dsimp only [U, V]
    ring
  have huQ (h : 0 < Q) : 0 < U := by
    have huv : 0 < U * V := pos_of_mul_pos_right (eqQ ▸ h) (inv_nonneg.2 hc₄.le)
    by_contra! hu
    have hV : 0 ≤ V := by dsimp only [U, V] at hu ⊢; linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu hV)) huv
  obtain ⟨hu, hV, hEq⟩ := direct_scaled_powers E hc₄ eqQ hv.2 huQ
  refine ⟨⟨hv.1, ⟨hs, hu⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change (-4 * env "c") ^ (-1 * env "p") = _
    rw [neg_one_mul]
  · rw [← hEq]
    ring

def positiveRealRule : CalculusRule := positiveRealFor weight weightedVars "01_02_02_04"

def negativeRealRule : CalculusRule := negativeRealFor weight weightedVars "01_02_02_04"

theorem positiveRealRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveRealRule .real :=
  positive_real_for_holds_real _ _ _

theorem negativeRealRule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] negativeRealRule .real :=
  negative_real_for_holds_real _ _ _

private theorem scaled_deriv {K : Type} [NontriviallyNormedField K] (c b s x : K) :
    HasStrictDerivAt (fun v : K => 2 * c * v ^ 2 + b + s) (2 * c * (2 * x)) x := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
    (((hasStrictDerivAt_pow 2 x).const_mul (2 * c)).add_const b).add_const s

private theorem cancel {K : Type} [Field K] {x u v : K} (hu : u ≠ 0) (hv : v ≠ 0) (g : K) :
    (x * (u * v)⁻¹) * (g * (u * v)) = g * x := by field_simp

theorem realFor_holds_real (G : Expr) (vars : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (realFor G vars sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t hF => ?_
  simp only [realFor, written, x, a, b, c, quartic, discr, base, root, product, pwr,
    add, neg, mul, sq] at hc hF ⊢
  read_rule at hc hF ⊢
  generalize env "a" = a, env "b" = b, env "c" = c, env "p" = p at hc hF ⊢
  let s := (FieldInterpretation.real.withHeadInterpretation E).root
    (b ^ 2 + -1 * (4 * a * c)) 2
  have hs₀ : (FieldInterpretation.real.withHeadInterpretation E).rootDefined
      (b ^ 2 + -1 * (4 * a * c)) 2 := ⟨intValue_real_two, hc.2.elim (fun h => le_of_lt h) (fun h => le_of_eq h.symm)⟩
  have hQ := scaled_factor hc.1 ((SquareRootLaws.real E).sq _ hs₀)
  let Q := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  let U := fun x : ℝ => 2 * c * x ^ 2 + b + s
  let V := fun x : ℝ => 2 * c * x ^ 2 + b + -1 * s
  have hD := L.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) hF.2
  have hk := eventually_pow_div_mul_abs_pow_eq E (Q := Q) (U := U) (V := V) (p := p)
    (inv_ne_zero (mul_ne_zero (by norm_num) hc.1))
    (hD.mono fun x hx => ⟨hQ x, scaled_deriv _ _ _ x, scaled_deriv _ _ _ x, hx⟩) 1
  refine ⟨(PowerExtension.realWithHeads E).pow (Q t) p *
    ((PowerExtension.realWithHeads E).pow |U t| p * (PowerExtension.realWithHeads E).pow |V t| p)⁻¹, ?_⟩
  filter_upwards [hk] with x ⟨hU, hV, hk⟩ hx
  have nu := L.alg.ne_zero _ _ hU
  have nv := L.alg.ne_zero _ _ hV
  simp only [withHeadInterpretation_abs, withHeadInterpretation_abs_defined, true_and,
    L.pow.pow_neg_one, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hx ⊢
  have eqC : (PowerExtension.realWithHeads E).pow (Q x) p *
      ((PowerExtension.realWithHeads E).pow |U x| p * (PowerExtension.realWithHeads E).pow |V x| p)⁻¹ =
      (PowerExtension.realWithHeads E).pow (Q t) p *
        ((PowerExtension.realWithHeads E).pow |U t| p * (PowerExtension.realWithHeads E).pow |V t| p)⁻¹ := by
    simpa only [one_mul] using hk
  refine ⟨⟨hx.1, ⟨hs₀, hU⟩, ⟨hs₀, hV⟩⟩,
    ⟨hx.2, ⟨⟨hs₀, hU⟩, ⟨hs₀, hV⟩⟩, mul_ne_zero nu nv⟩, eqC, ?_⟩
  change _ * _ = _ * (PowerExtension.realWithHeads E).pow (Q x) p
  rw [← eqC]
  exact cancel nu nv _

theorem realRule_holds_real : CalculusRule.HoldsForAllExponentsWithHeads [] realRule .real :=
  realFor_holds_real weight weightedVars "01_02_02_04"

private def Chart (E : HeadInterpretation ℂ) :=
  HasValueOffCuts (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E) .complex ["x", "I1"]

private noncomputable def val (E : HeadInterpretation ℂ) :=
  evalWithPowers (FieldInterpretation.complex.withHeadInterpretation E)
    (PowerExtension.complexWithHeads E)

private theorem root_chart (literal : Bool) (E : HeadInterpretation ℂ) (ρ : String → ℂ) :
    Chart E ρ (root (discrFor literal)) := by
  cases literal <;> simp [Chart, root, discrFor, evenDiscr, discr, sq, neg, add, mul, a, b, c, HasValueOffCuts, Expr.closed,
    PrincipalDomain.complex, evalWithPowers, intValue_complex_two,
    Expr.variesWith, Expr.varList, intValue?_intCast]

private theorem factor_chart (literal : Bool) (E : HeadInterpretation ℂ) (ρ : String → ℂ) :
    Chart E ρ (baseFor literal (root (discrFor literal))) ∧ Chart E ρ (baseFor literal (neg (root (discrFor literal)))) := by
  have h := root_chart literal E ρ
  cases literal <;>
    simp only [Chart, discrFor, evenDiscr, neg, mul, c, Bool.false_eq_true, ite_false, ite_true] at h <;>
    simp [Chart, baseFor, evenBase, base, discrFor, evenDiscr, sq, neg, add, mul, b, c, x, HasValueOffCuts, Expr.closed,
    evalWithPowers, intValue?_intCast, h]

private theorem on_factor_cuts (literal : Bool) (E : HeadInterpretation ℂ) (ρ : String → ℂ) {G : Expr} :
    Chart E ρ (undefinedOnBranchCutsOf (mul G (pwr (quarticFor literal))) [baseFor literal (root (discrFor literal)), baseFor literal (neg (root (discrFor literal)))]) ↔
    Chart E ρ (mul G (pwr (quarticFor literal))) ∧ val E ρ (baseFor literal (root (discrFor literal))) ∈ Complex.slitPlane ∧
      val E ρ (baseFor literal (neg (root (discrFor literal)))) ∈ Complex.slitPlane := by
  have h := factor_chart literal E ρ
  have hInt (k : ℤ) : (FieldInterpretation.complex.withHeadInterpretation E).toInt? (1 / 2) ≠ some k :=
    fun hk => one_half_ne_int k (((FieldInterpretation.complex.withHeadInterpretation E).toInt?_eq _ _).1 hk)
  have hh (s : Expr) (hs : Chart E ρ (baseFor literal s)) :
      Chart E ρ (.pow (baseFor literal s) (.app2 .div (.int 1) (.int 2))) ↔
        val E ρ (baseFor literal s) ∈ Complex.slitPlane := by
    have hm : (baseFor literal s).variesWith ["x", "I1"] = true := by
      cases literal <;> simp only [baseFor, evenBase, base, add, mul, sq, x, Expr.variesWith, Expr.varList, List.any_append, List.any_cons, List.any_nil, List.contains, Bool.false_eq_true, ite_false, ite_true,
        beq_self_eq_true, Bool.true_or, Bool.false_or, Bool.or_false, Bool.or_true, List.elem_cons]
    unfold Chart at hs ⊢
    simp only [HasValueOffCuts, Expr.closed, evalWithPowers, Int.cast_one, Int.cast_ofNat,
      two_ne_zero, hs, true_and, hm, hInt, false_and, exists_false, false_or,
      complex_power_half_defined_iff_mem_slitPlane]
    exact (and_iff_right (show (2 : ℂ) ≠ 0 from two_ne_zero)).trans (by simp only [and_false, false_or, val])

  change (Chart E ρ (mul G (pwr (quarticFor literal))) ∧ (True ∧ Chart E ρ (.pow (baseFor literal (neg (root (discrFor literal)))) _))) ∧
    (True ∧ Chart E ρ (.pow (baseFor literal (root (discrFor literal))) _)) ↔ _
  rw [hh _ h.2, hh _ h.1]
  tauto

/-- The complex split is usable at the original point if both scaled factors
are on the principal slit plane there; continuity makes the same chart valid
locally. The constant discriminant is not subject to a moving cut. -/
theorem complex_factor_applies_at (literal : Bool) (E : HeadInterpretation ℂ)
    (G : Expr) (vars : List String) (sectionId : String) (env : String → ℂ) (t : ℂ) :
    let S := CoverageReading.complex E
    let J := complexShape literal G vars sectionId
    let U := baseFor literal (root (discrFor literal))
    let V := baseFor literal (neg (root (discrFor literal)))
    let I := FieldInterpretation.complex.withHeadInterpretation E
    let P := PowerExtension.complexWithHeads E
    let value := evalWithPowers I P (Function.update env "x" t)
    S.AppliesAt J env t ↔ S.SourceAt J env t ∧
      value U ∈ Complex.slitPlane ∧ value V ∈ Complex.slitPlane := by
  dsimp only
  let U := baseFor literal (root (discrFor literal))
  let V := baseFor literal (neg (root (discrFor literal)))
  let ρ := Function.update env "x"
  have hcont (r : Expr) (hr : ∀ y, val E (ρ y) r = val E (ρ 0) r) :
      Continuous (fun y : ℂ => val E (ρ y) (baseFor literal r)) := by
    have h₂ (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := eval_int_two_pow E z
    have eq (y : ℂ) : val E (ρ y) (baseFor literal r) = 2 * env "c" * y ^ 2 +
        (if literal then 0 else env "b") + val E (ρ 0) r := by
      rw [← hr y]
      cases literal <;> simp [val, ρ, baseFor, evenBase, base, b, c, x, add, mul, sq, evalWithPowers, h₂]
    simp only [eq]
    fun_prop
  have hr (y : ℂ) : val E (ρ y) (root (discrFor literal)) = val E (ρ 0) (root (discrFor literal)) := by
    cases literal <;> simp [val, ρ, root, discrFor, evenDiscr, discr, a, b, c, add, neg, mul, sq, evalWithPowers]
  have hs (y : ℂ) : val E (ρ y) (neg (root (discrFor literal))) =
      val E (ρ 0) (neg (root (discrFor literal))) := by
    simpa only [show ∀ v, val E (ρ v) (neg (root (discrFor literal))) =
      (-1 : ℂ) * val E (ρ v) (root (discrFor literal)) from
      fun v => by simp [val, neg, mul, evalWithPowers]] using congrArg ((-1 : ℂ) * ·) (hr y)
  change (_ ∧ ∀ᶠ y in 𝓝 t, Chart E (ρ y) (undefinedOnBranchCutsOf (mul G (pwr (quarticFor literal))) [U, V])) ↔
    (_ ∧ ∀ᶠ y in 𝓝 t, Chart E (ρ y) (mul G (pwr (quarticFor literal)))) ∧ _ ∧ _
  constructor
  · rintro ⟨hg, h⟩
    have h' := h.mono fun y hy => (on_factor_cuts literal E (ρ y)).1 hy
    exact ⟨⟨hg, h'.mono fun _ hy => hy.1⟩, h'.self_of_nhds.2⟩
  · rintro ⟨⟨hg, h⟩, hU, hV⟩
    refine ⟨hg, ?_⟩
    filter_upwards [h,
      (hcont _ hr).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hU),
      (hcont _ hs).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds hV)] with y hy h₁ h₂
    exact (on_factor_cuts literal E (ρ y)).2 ⟨hy, h₁, h₂⟩

private theorem power_chart (E : HeadInterpretation ℂ) (ρ : String → ℂ) (B : Expr)
    (hv : B.variesWith ["x", "I1"] = true) :
    Chart E ρ (pwr B) ↔ Chart E ρ B ∧ (PowerExtension.complexWithHeads E).powDefined (val E ρ B) (ρ "p") := by
  simp only [Chart, pwr, HasValueOffCuts, Expr.closed, Bool.false_eq_true, false_and, false_or,
    evalWithPowers, true_and, hv, val]

theorem complex_shape_holds_complex (literal : Bool) (G : Expr) (vars : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (complexShape literal G vars sectionId) .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.complexWithHeads E
  let P := PowerExtension.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  simp only [CalculusRule.HoldsOnDomainOffBranchCuts, CalculusRule.HoldsOnDomain, written,
    CalculusRule.varyingVariables, CalculusRule.residualIntegralHoles, undefinedAtZerosOf, complexShape]
  refine ⟨?_, by simp, ?_⟩
  · intro _ env hc t ht
    have hc0 := hc (.ne c (.int 0)) (by simp)
    simp only [ConditionHoldsWithPrincipalValues, c, HasValueOffCuts] at hc0
    read_rule at hc0
    let U := baseFor literal (root (discrFor literal))
    let V := baseFor literal (neg (root (discrFor literal)))
    let value (e : Expr) (x : ℂ) := evalWithPowers I P (Function.update env "x" x) e
    let B : ℂ := if literal then 0 else env "b"
    have hEval (r : Expr) (y : ℂ) :
        value (baseFor literal r) y = 2 * env "c" * y ^ 2 + B + value r y := by
      have h₂ (z : ℂ) : P.pow z 2 = z ^ 2 := eval_int_two_pow E z
      cases literal <;>
        simp [value, B, baseFor, evenBase, base, a, b, c, x, add, mul, sq, evalWithPowers, h₂]
    have hfreq := frequently_all_off_cut (f := value) (es := [U, V]) (by
      intro e he y
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      have key (r : ℂ) : VariesNear (fun x : ℂ => 2 * env "c" * x ^ 2 + B + r) y :=
        variesNear_quadratic (A := B + r) (B := 0) (C := 2 * env "c")
          (.inr (mul_ne_zero two_ne_zero hc0)) (fun x => by ring) y
      have hconst (v : ℂ) : value (root (discrFor literal)) v = value (root (discrFor literal)) 0 := by
        cases literal <;> simp [value, root, discrFor, evenDiscr, discr, a, b, c, add, neg, mul, sq, evalWithPowers]
      rcases he with rfl | rfl
      · change VariesNear (fun v => value (baseFor literal (root (discrFor literal))) v) y
        simp only [hEval, hconst]
        exact key _
      · change VariesNear (fun v => value (baseFor literal (neg (root (discrFor literal)))) v) y
        simp only [hEval, show ∀ v, value (neg (root (discrFor literal))) v =
          (-1 : ℂ) * value (root (discrFor literal)) v from fun _ => by simp [value, neg, mul, evalWithPowers], hconst]
        exact key _) t
    refine (hfreq.and_eventually ht.eventually_nhds).mono fun v ⟨hv, ht⟩ => ?_
    filter_upwards [hv, ht] with y hy ht
    have hU := hy U (by simp)
    have hV := hy V (by simp)
    exact (on_factor_cuts literal E _).2 ⟨ht, hU, hV⟩
  · intro env hc t ht
    have hc0 := hc (.ne c (.int 0)) (by simp)
    simp only [ConditionHoldsWithPrincipalValues, c, HasValueOffCuts] at hc0
    read_rule at hc0
    let ρ (v : ℂ) := Function.update env "x" v
    let U := baseFor literal (root (discrFor literal))
    let V := baseFor literal (neg (root (discrFor literal)))
    let F := mul G (pwr (quarticFor literal))
    have ht' := ht.mono fun y hy => (on_factor_cuts literal E (ρ y)).1 hy
    have pow2 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 2 = z ^ 2 := eval_int_two_pow E z
    have pow4 (z : ℂ) : (PowerExtension.complexWithHeads E).pow z 4 = z ^ 4 := by
      change z ^ ((4 : ℤ) : ℂ) = z ^ 4
      rw [Complex.cpow_intCast]; rfl
    let B : ℂ := if literal then 0 else env "b"
    let s := I.root (B ^ 2 + -1 * (4 * env "a" * env "c")) 2
    have eU (y : ℂ) : val E (ρ y) U = 2 * env "c" * y ^ 2 + B + s := by
      cases literal <;> simp [val, ρ, U, B, s, I, baseFor, evenBase, base, root,
        discrFor, evenDiscr, discr, a, b, c, x, add, neg, mul, sq, evalWithPowers, pow2]
    have eV (y : ℂ) : val E (ρ y) V = 2 * env "c" * y ^ 2 + B + -1 * s := by
      cases literal <;> simp [val, ρ, V, B, s, I, baseFor, evenBase, base, root,
        discrFor, evenDiscr, discr, a, b, c, x, add, neg, mul, sq, evalWithPowers, pow2]
    have eQ (y : ℂ) : val E (ρ y) (quarticFor literal) = env "a" + B * y ^ 2 + env "c" * y ^ 4 := by
      cases literal <;> simp [val, ρ, B, quarticFor, quartic, evenQuartic, a, b, c, x, add, mul, sq,
        evalWithPowers, pow2, pow4]
    have hQ (y : ℂ) : val E (ρ y) (quarticFor literal) = (4 * env "c")⁻¹ * (val E (ρ y) U * val E (ρ y) V) := by
      rw [eQ, eU, eV]
      exact scaled_factor hc0 (complex_root_sq E _) y
    have hdu (y : ℂ) : HasStrictDerivAt (fun x => val E (ρ x) U) (2 * env "c" * (2 * y)) y := by
      simp only [eU]; exact scaled_deriv _ _ _ y
    have hdv (y : ℂ) : HasStrictDerivAt (fun x => val E (ρ x) V) (2 * env "c" * (2 * y)) y := by
      simp only [eV]; exact scaled_deriv _ _ _ y
    have hU (y : ℂ) (hy : val E (ρ y) U ∈ Complex.slitPlane) : P.powDefined (val E (ρ y) U) (env "p") := .inl hy
    have hV (y : ℂ) (hy : val E (ρ y) V ∈ Complex.slitPlane) : P.powDefined (val E (ρ y) V) (env "p") := .inl hy
    have hp (y : ℂ) (hy : Chart E (ρ y) F) : P.powDefined (val E (ρ y) (quarticFor literal)) (env "p") := by
      have hz : Chart E (ρ y) (pwr (quarticFor literal)) := hy.2
      simpa [ρ, Function.update_of_ne] using ((power_chart E (ρ y) (quarticFor literal) (by cases literal <;> decide)).1 hz).2
    have hk := eventually_pow_div_mul_pow_eq L (Q := fun y => val E (ρ y) (quarticFor literal))
      (U := fun y => val E (ρ y) U) (V := fun y => val E (ρ y) V) (p := env "p")
      (inv_ne_zero (mul_ne_zero (by norm_num) hc0))
      (ht'.mono fun y hy => ⟨hQ y, hdu y, hdv y, hp y hy.1, hU y hy.2.1, hV y hy.2.2⟩) 1
    have hr (y : ℂ) (hy : Chart E (ρ y) F ∧ val E (ρ y) U ∈ Complex.slitPlane ∧
        val E (ρ y) V ∈ Complex.slitPlane) : Chart E (ρ y) (mul G (product U V)) := by
      have h := factor_chart literal E (ρ y)
      have hu := (power_chart E (ρ y) U (by cases literal <;> decide)).2 ⟨h.1, by simpa [ρ] using hU y hy.2.1⟩
      have hv := (power_chart E (ρ y) V (by cases literal <;> decide)).2 ⟨h.2, by simpa [ρ] using hV y hy.2.2⟩
      exact ⟨hy.1.1, hu, hv⟩
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.map_cons,
      List.map_nil]
    refine ⟨ht'.mono hr, fun Φ hΦ => ⟨?_, ?_⟩⟩
    · let σ (v : ℂ) := assignmentWithIntegralValues env ["I1"] Φ "x" v
      have eqQ (v : ℂ) : val E (σ v) (quarticFor literal) = val E (ρ v) (quarticFor literal) := by
        cases literal <;> simp [val, σ, ρ, quarticFor, evenQuartic, quartic, a, b, c, x, sq, add, mul, evalWithPowers, assignmentWithIntegralValues]
      have eqU (v : ℂ) : val E (σ v) U = val E (ρ v) U := by
        cases literal <;> simp [val, σ, ρ, U, baseFor, evenBase, base, root, discrFor, evenDiscr, discr, a, b, c, x, sq, add, neg, mul, evalWithPowers,
          assignmentWithIntegralValues]
      have eqV (v : ℂ) : val E (σ v) V = val E (ρ v) V := by
        cases literal <;> simp [val, σ, ρ, V, baseFor, evenBase, base, root, discrFor, evenDiscr, discr, a, b, c, x, sq, add, neg, mul, evalWithPowers,
          assignmentWithIntegralValues]
      have hbase (v : ℂ) : Chart E (σ v) (quarticFor literal) := by
        unfold Chart
        cases literal <;> simp [quarticFor, evenQuartic, quartic, a, b, c, x, sq, add, mul, HasValueOffCuts, Expr.closed, evalWithPowers,
          intValue?_intCast]
      filter_upwards [ht'] with y hy
      have hpy : σ y "p" = env "p" := by simp [σ, assignmentWithIntegralValues]
      have h := factor_chart literal E (σ y)
      have hu := (power_chart E (σ y) U (by cases literal <;> decide)).2 ⟨h.1, by rw [eqU, hpy]; exact hU y hy.2.1⟩
      have hv := (power_chart E (σ y) V (by cases literal <;> decide)).2 ⟨h.2, by rw [eqV, hpy]; exact hV y hy.2.2⟩
      have hq := (power_chart E (σ y) (quarticFor literal) (by cases literal <;> decide)).2 ⟨hbase y, by rw [eqQ, hpy]; exact hp y hy.1⟩
      have hn : val E (σ y) (product U V) ≠ 0 := by
        change P.pow (val E (σ y) U) (σ y "p") * P.pow (val E (σ y) V) (σ y "p") ≠ 0
        rw [eqU, eqV, hpy]
        exact mul_ne_zero (L.alg.ne_zero _ _ (hU y hy.2.1)) (L.alg.ne_zero _ _ (hV y hy.2.2))
      change Chart E (σ y) (mul (mul (pwr (quarticFor literal)) (.pow (product U V) (.int (-1)))) (.var "I1"))
      refine ⟨⟨hq, ⟨⟨hu, hv⟩, trivial, .inl ⟨rfl, -1, ?_, fun _ => hn⟩⟩⟩, trivial⟩
      exact (I.toInt?_eq _ _).2 (by rfl)
    · rw [evalWithPowers_undefinedOnBranchCutsOf]
      let A (v : ℂ) := val E (ρ v) (pwr (quarticFor literal))
      let B (v : ℂ) := val E (ρ v) (pwr U)
      let C (v : ℂ) := val E (ρ v) (pwr V)
      let W (v : ℂ) := val E (ρ v) G
      have hΦ' : HasDerivAt (Φ "I1") (W t * (B t * C t)) t := hΦ
      have hk' : ∀ᶠ v in 𝓝 t, A v * (B v * C v)⁻¹ = A t * (B t * C t)⁻¹ := by
        have h (v : ℂ) (D : Expr) : val E (ρ v) (pwr D) = P.pow (val E (ρ v) D) (env "p") := by
          simp [P, val, pwr, ρ, evalWithPowers]
        simpa only [A, B, C, h, one_mul] using hk
      have hb : B t ≠ 0 := L.alg.ne_zero _ _ (hU t ht'.self_of_nhds.2.1)
      have hcv : C t ≠ 0 := L.alg.ne_zero _ _ (hV t ht'.self_of_nhds.2.2)
      have h := ((hΦ'.const_mul (A t * (B t * C t)⁻¹)).congr_of_eventuallyEq
        (hk'.mono fun y hy => congrArg (· * Φ "I1" y) hy)).congr_deriv (cancel hb hcv (W t))
      convert h using 1
      · funext y
        cases literal <;>
          simp only [A, B, C, W, ρ, U, V, val, written, pwr, baseFor, evenBase, base, root, discrFor,
            evenDiscr, discr, quarticFor, quartic, evenQuartic, x, a, b, c, mul, add, neg, sq, product, Bool.false_eq_true, ite_false, ite_true] <;>
          read_rule <;> rw [L.pow.pow_neg_one]
      · rfl

theorem complexFor_holds_complex (G : Expr) (vars : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (complexFor G vars sectionId) .complex :=
  complex_shape_holds_complex false G vars sectionId

theorem complexRule_holds_complex : CalculusRule.HoldsForAllExponentsWithHeads [] complexRule .complex :=
  complexFor_holds_complex weight weightedVars "01_02_02_04"

theorem complex_even_rule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] complexEvenRule .complex :=
  complex_shape_holds_complex true _ _ _

/-- At every real point of the factor rule, the absolute bases are genuine
quadratic binomials on a neighborhood, with fixed coefficient signs. -/
theorem real_signed_handoff (E : HeadInterpretation ℝ) {a b c p t : ℝ}
    (hc : c ≠ 0) (hΔ : 0 ≤ b ^ 2 - 4 * a * c)
    (h : (PowerExtension.realWithHeads E).powDefined (a + b * t ^ 2 + c * t ^ 4) p) :
    let s := Real.sqrt (b ^ 2 - 4 * a * c)
    let U := fun x : ℝ => 2 * c * x ^ 2 + b + s
    let V := fun x : ℝ => 2 * c * x ^ 2 + b + -1 * s
    ∃ σ τ K : ℝ, σ * σ = 1 ∧ τ * τ = 1 ∧ ∀ᶠ x in 𝓝 t,
      0 < σ * U x ∧ 0 < τ * V x ∧
      K * ((σ * U x) ^ p * (τ * V x) ^ p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
  intro s U V
  let Q := fun x : ℝ => a + b * x ^ 2 + c * x ^ 4
  let L := InterpretationLaws.realWithHeads E
  let P := PowerExtension.realWithHeads E
  have hQ : ∀ x, Q x = (4 * c)⁻¹ * (U x * V x) :=
    scaled_factor hc (by simpa only [s, sub_eq_add_neg, neg_one_mul] using Real.sq_sqrt hΔ)
  have hn : U t ≠ 0 ∧ V t ≠ 0 := by
    have hqt : Q t ≠ 0 := L.pow.ne_zero _ _ h
    rw [hQ] at hqt
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul hqt)
  have hu := (scaled_deriv c b s t).hasDerivAt.continuousAt
  have hv := (scaled_deriv c b (-1 * s) t).hasDerivAt.continuousAt
  obtain ⟨σ, hσ, hU⟩ := exists_sign_eventually_abs_eq_mul (w := U) hu hn.1
  obtain ⟨τ, hτ, hV⟩ := exists_sign_eventually_abs_eq_mul (w := V) hv hn.2
  have hnear := L.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) h
  have hm := eventually_pow_div_mul_abs_pow_eq E (Q := Q) (U := U) (V := V) (p := p)
    (inv_ne_zero (mul_ne_zero (by norm_num) hc))
    (hnear.mono fun x hx => ⟨hQ x, scaled_deriv _ _ _ x, scaled_deriv _ _ _ x, hx⟩) 1
  refine ⟨σ, τ, P.pow (Q t) p * (P.pow |U t| p * P.pow |V t| p)⁻¹, hσ, hτ, ?_⟩
  filter_upwards [hU, hV, hm] with x hux hvx ⟨hu, hv, hK⟩
  simp only [one_mul] at hK
  rw [← hux.2, ← hvx.2]
  exact ⟨abs_pos.2 hux.1, abs_pos.2 hvx.1, by
    change (P.pow (Q t) p * (P.pow |U t| p * P.pow |V t| p)⁻¹) *
      (P.pow |U x| p * P.pow |V x| p) = P.pow (Q x) p
    rw [← hK]
    simpa only [one_mul] using cancel (x := P.pow (Q x) p) (L.alg.ne_zero _ _ hu) (L.alg.ne_zero _ _ hv) 1⟩

/-- Re-centering a complex split chart at a source point uses two fixed
coefficient multipliers, so it does not impose additional cuts on that germ.
The coefficient values of the two binomials are normalized to one there. -/
theorem complex_recentered_handoff (E : HeadInterpretation ℂ) {a b c p t : ℂ}
    (hc : c ≠ 0)
    (h : (PowerExtension.complexWithHeads E).powDefined (a + b * t ^ 2 + c * t ^ 4) p) :
    let s := (FieldInterpretation.complex.withHeadInterpretation E).root (b ^ 2 + -1 * (4 * a * c)) 2
    let U := fun x : ℂ => (2 * c * x ^ 2 + b + s) / (2 * c * t ^ 2 + b + s)
    let V := fun x : ℂ => (2 * c * x ^ 2 + b + -1 * s) / (2 * c * t ^ 2 + b + -1 * s)
    U t = 1 ∧ V t = 1 ∧ ∀ᶠ x in 𝓝 t,
      U x ∈ Complex.slitPlane ∧ V x ∈ Complex.slitPlane ∧
      (a + b * t ^ 2 + c * t ^ 4) ^ p * (U x ^ p * V x ^ p) = (a + b * x ^ 2 + c * x ^ 4) ^ p := by
  intro s U V
  let Q := fun x : ℂ => a + b * x ^ 2 + c * x ^ 4
  let U₀ := fun x : ℂ => 2 * c * x ^ 2 + b + s
  let V₀ := fun x : ℂ => 2 * c * x ^ 2 + b + -1 * s
  let P := PowerExtension.complexWithHeads E
  let L := InterpretationLaws.complexWithHeads E
  have hQ₀ : ∀ x, Q x = (4 * c)⁻¹ * (U₀ x * V₀ x) := scaled_factor hc (complex_root_sq E _)
  have hn : U₀ t ≠ 0 ∧ V₀ t ≠ 0 := by
    have hqt : Q t ≠ 0 := L.pow.ne_zero _ _ h
    rw [hQ₀] at hqt
    exact mul_ne_zero_iff.1 (right_ne_zero_of_mul hqt)
  have hu : U t = 1 := div_self hn.1
  have hv : V t = 1 := div_self hn.2
  have hQ (x : ℂ) : Q x = ((4 * c)⁻¹ * U₀ t * V₀ t) * (U x * V x) := by
    rw [hQ₀]
    change _ = ((4 * c)⁻¹ * U₀ t * V₀ t) * (U₀ x / U₀ t * (V₀ x / V₀ t))
    field_simp [hn.1, hn.2, hc]
  have hU (x : ℂ) : HasStrictDerivAt U (2 * c * (2 * x) / U₀ t) x :=
    (scaled_deriv c b s x).div_const _
  have hV (x : ℂ) : HasStrictDerivAt V (2 * c * (2 * x) / V₀ t) x :=
    (scaled_deriv c b (-1 * s) x).div_const _
  have hUs := (hU t).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (hu ▸ Complex.one_mem_slitPlane))
  have hVs := (hV t).hasDerivAt.continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (hv ▸ Complex.one_mem_slitPlane))
  have hP := L.eventually_powDefined (show ContinuousAt Q t by dsimp [Q]; fun_prop) h
  have hm := eventually_pow_div_mul_pow_eq L (Q := Q) (U := U) (V := V) (p := p)
    (K := (4 * c)⁻¹ * U₀ t * V₀ t) (mul_ne_zero (mul_ne_zero (inv_ne_zero (mul_ne_zero (by norm_num) hc)) hn.1) hn.2) (by
      filter_upwards [hUs, hVs, hP] with x hx hy hz
      exact ⟨hQ x, hU x, hV x, hz, .inl hx, .inl hy⟩) 1
  refine ⟨hu, hv, ?_⟩
  filter_upwards [hUs, hVs, hm] with x hx hy hz
  refine ⟨hx, hy, ?_⟩
  change P.pow (Q t) p * (P.pow (U x) p * P.pow (V x) p) = P.pow (Q x) p
  have hOne : (PowerExtension.complexWithHeads E).pow 1 p = 1 := Complex.one_cpow _
  simp only [hu, hv, hOne, one_mul, mul_one, inv_one] at hz
  rw [← hz]
  simpa only [one_mul] using cancel (x := P.pow (Q x) p)
    (L.alg.ne_zero _ _ (show P.powDefined (U x) p from .inl hx))
    (L.alg.ne_zero _ _ (show P.powDefined (V x) p from .inl hy)) 1

/-- The constant multiplier is `(4c)^(-p)` because the two literal
quadratic factors multiply to `4c` times the quartic. -/
def integerEvenFor (id : String) (G : Expr) (names : List String) : CalculusRule where
  id := id
  x := "x"
  shape := .antiderivRec
  body := mul G (pwr evenQuartic)
  result := mul (.pow (mul (.int 4) c) (neg (.var "p"))) (.var "I1")
  integrals := [("I1", mul G (product (evenBase (root evenDiscr)) (evenBase (neg (root evenDiscr)))))]
  independent := names
  conditions := [.ne c (.int 0), .ge evenDiscr (.int 0), .int (.var "p")]
  priority := 100000
  description := "Expose literal quadratic poles of the even quartic"
  provenance := ⟨.derived, []⟩

/-- The two ordinary factors multiply to `4c` times the quartic, so the
integral order gives the constant multiplier `(4c)^(-p)`. -/
def weightedIntegerEvenRule : CalculusRule :=
  integerEvenFor "integration.rubiExtension01_02_02_04FactorIntegerEven" weight
    ["d", "e", "f", "m", "q", "a", "c", "p"]

theorem integer_even_real (E : HeadInterpretation ℝ) (id : String) (G : Expr) (names : List String) :
    let r := integerEvenFor id G names
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E)
      (PowerExtension.realWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [integerEvenFor, x, a, c, evenQuartic, evenDiscr, evenBase, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd, j, hj⟩ := hc
  have hj' : env "p" = (j : ℝ) := hj
  let Δ := -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := ⟨intValue_real_two, hd.elim (fun h => le_of_lt h) (fun h => le_of_eq h.symm)⟩
  have hc₄ : 4 * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  refine ⟨(4 * env "c") ^ (-j), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + s
  let V := 2 * env "c" * v ^ 2 + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_mul, add_zero] using
      scaled_factor (b := 0) hc (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using (show s ^ 2 = Δ from (SquareRootLaws.real E).sq Δ hs)) v
  have hQ : P.powDefined Q (env "p") := hv.2
  have huv : U * V ≠ 0 := by
    intro hz
    exact L.pow.ne_zero _ _ hQ (by rw [eqQ, hz, mul_zero])
  have hU : P.powDefined U (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).1, j, hj'⟩
  have hV : P.powDefined V (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).2, j, hj'⟩
  have hn : -1 * env "p" = ((-j : ℤ) : ℝ) := by rw [hj', Int.cast_neg, neg_one_mul]
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inr ⟨hc₄, -j, hn⟩
  refine ⟨⟨hv.1, ⟨hs, hU⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change P.pow (4 * env "c") (-1 * env "p") = _
    rw [hn, show ∀ (v : ℝ) (k : ℤ), P.pow v k = v ^ k from fun v k => Real.rpow_intCast v k]
  · change (4 * env "c") ^ (-j) * (_ * (P.pow U (env "p") * P.pow V (env "p"))) =
      _ * P.pow Q (env "p")
    simp only [hj', show ∀ (v : ℝ) (k : ℤ), P.pow v k = v ^ k from fun v k => Real.rpow_intCast v k,
      eqQ, mul_zpow, inv_zpow, zpow_neg]
    ring

theorem integer_even_complex (E : HeadInterpretation ℂ) (id : String) (G : Expr) (names : List String) :
    let r := integerEvenFor id G names
    ReductionHoldsForAllExponents (FieldInterpretation.complex.withHeadInterpretation E)
      (PowerExtension.complexWithHeads E) r.x r.conditions r.body r.result r.integrals := by
  dsimp only
  let L := InterpretationLaws.complexWithHeads E
  let I := FieldInterpretation.complex.withHeadInterpretation E
  let P := PowerExtension.complexWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [integerEvenFor, x, a, c, evenQuartic, evenDiscr, evenBase, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd, j, hj⟩ := hc
  have hj' : env "p" = (j : ℂ) := hj
  let Δ := -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := by
    refine ⟨intValue_complex_two, ?_⟩
    rcases hd with h | h
    · exact .inl (Complex.mem_slitPlane_iff.mpr (.inl h.2.2))
    · exact .inr h
  have hc₄ : 4 * env "c" ≠ 0 := mul_ne_zero (by norm_num) hc
  refine ⟨(4 * env "c") ^ (-j), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + s
  let V := 2 * env "c" * v ^ 2 + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_mul, add_zero] using
      scaled_factor (b := 0) hc (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using (show s ^ 2 = Δ from (SquareRootLaws.complex E).sq Δ hs)) v
  have hQ : P.powDefined Q (env "p") := hv.2
  have huv : U * V ≠ 0 := by
    intro hz
    exact L.pow.ne_zero _ _ hQ (by rw [eqQ, hz, mul_zero])
  have hU : P.powDefined U (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).1, j, hj'⟩
  have hV : P.powDefined V (env "p") := .inr ⟨(mul_ne_zero_iff.mp huv).2, j, hj'⟩
  have hn : -1 * env "p" = ((-j : ℤ) : ℂ) := by rw [hj', Int.cast_neg, neg_one_mul]
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inr ⟨hc₄, -j, hn⟩
  refine ⟨⟨hv.1, ⟨hs, hU⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change P.pow (4 * env "c") (-1 * env "p") = _
    rw [hn, show ∀ (v : ℂ) (k : ℤ), P.pow v k = v ^ k from fun v k => Complex.cpow_intCast v k]
  · change (4 * env "c") ^ (-j) * (_ * (P.pow U (env "p") * P.pow V (env "p"))) =
      _ * P.pow Q (env "p")
    simp only [hj', show ∀ (v : ℂ) (k : ℤ), P.pow v k = v ^ k from fun v k => Complex.cpow_intCast v k,
      eqQ, mul_zpow, inv_zpow, zpow_neg]
    ring

theorem weighted_integer_even_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] weightedIntegerEvenRule .real := by
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => integer_even_real E _ _ _⟩

theorem weighted_integer_even_rule_holds_complex :
    CalculusRule.HoldsForAllExponentsWithHeads [] weightedIntegerEvenRule .complex := by
  apply CalculusRule.HoldsForAllExponentsWithHeads.of_off_all_cuts (by decide)
  exact ⟨by simp [AllHeadsHaveMeaning], fun E _ => integer_even_complex E _ _ _⟩

def reversedEvenLower : Expr := add (mul (mul (.int (-2)) c) (sq x)) (root evenDiscr)

/-- The multiplier restores the scale `-4c` after reversing one factor
so that both literal binomials are positive wherever the quartic is positive. -/
def negativeEvenFor (carrier : Expr) (names : List String) (sectionId : String) : CalculusRule :=
  { written "NegativeEvenReal" (evenBase (root evenDiscr)) reversedEvenLower [] [] carrier names sectionId with
    body := mul carrier (pwr evenQuartic)
    conditions := [.gt (.int 0) c, .ge evenDiscr (.int 0)]
    result := mul (.pow (mul (.int (-4)) c) (neg (.var "p"))) (.var "I1") }

def negativeEvenRule : CalculusRule :=
  negativeEvenFor weight ["a", "c", "d", "e", "f", "m", "p", "q"] "01_02_02_04"

theorem negative_even_for_holds_real (G : Expr) (names : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (negativeEvenFor G names sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [negativeEvenFor, reversedEvenLower, written, x, a, c, evenQuartic, evenDiscr, evenBase, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd⟩ := hc
  change env "c" < 0 at hc
  let Δ := -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := ⟨intValue_real_two, hd.elim le_of_lt (fun h => le_of_eq h.symm)⟩
  have hs₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hc₄ : 0 < -4 * env "c" := mul_pos_of_neg_of_neg (by norm_num) hc
  have hC : P.powDefined (-4 * env "c") (-1 * env "p") := .inl hc₄
  refine ⟨(-4 * env "c") ^ (-env "p"), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + s
  let V := -2 * env "c" * v ^ 2 + s
  have eqQ : Q = (-4 * env "c")⁻¹ * (U * V) := by
    have hF : Q = (4 * env "c")⁻¹ * (U * (2 * env "c" * v ^ 2 + -1 * s)) := by
      simpa only [Q, U, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_mul, add_zero] using
        scaled_factor (b := 0) hc.ne (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using (show s ^ 2 = Δ from (SquareRootLaws.real E).sq Δ hs)) v
    rw [hF]
    have h₄ : (-4 * env "c")⁻¹ = -((4 * env "c")⁻¹) := by rw [neg_mul, inv_neg]
    rw [h₄]
    dsimp only [U, V]
    ring
  have huQ (h : 0 < Q) : 0 < U := by
    have huv : 0 < U * V := pos_of_mul_pos_right (eqQ ▸ h) (inv_nonneg.2 hc₄.le)
    by_contra! hu
    have hV : 0 ≤ V := by dsimp only [U, V] at hu ⊢; linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hu hV)) huv
  obtain ⟨hu, hV, hEq⟩ := direct_scaled_powers E hc₄ eqQ hv.2 huQ
  refine ⟨⟨hv.1, ⟨hs, hu⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change (-4 * env "c") ^ (-1 * env "p") = _
    rw [neg_one_mul]
  · rw [← hEq]
    ring

theorem negative_even_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] negativeEvenRule .real :=
  negative_even_for_holds_real _ _ _

/-- The factors multiply to `4c` times the biquadratic, so the multiplier is `(4c)^(-p)` on the real chart. -/
def positiveEvenFor (carrier : Expr) (names : List String) (sectionId : String) : CalculusRule :=
  { written "PositiveEvenReal" (evenBase (root evenDiscr)) (evenBase (neg (root evenDiscr))) [] [] carrier names sectionId with
    body := mul carrier (pwr evenQuartic)
    conditions := [.gt c (.int 0), .ge evenDiscr (.int 0)]
    result := mul (.pow (mul (.int 4) c) (neg (.var "p"))) (.var "I1") }

def positiveEvenRule : CalculusRule :=
  positiveEvenFor weight ["a", "c", "d", "e", "f", "m", "p", "q"] "01_02_02_04"

theorem positive_even_for_holds_real (G : Expr) (names : List String) (sectionId : String) :
    CalculusRule.HoldsForAllExponentsWithHeads [] (positiveEvenFor G names sectionId) .real := by
  refine ⟨by simp [AllHeadsHaveMeaning], fun E _ => ?_⟩
  let L := InterpretationLaws.realWithHeads E
  let I := FieldInterpretation.real.withHeadInterpretation E
  let P := PowerExtension.realWithHeads E
  refine L.reduction_holds_of_factor_values (n := "I1") (by decide) fun env hc t _ => ?_
  simp only [positiveEvenFor, written, x, a, c, evenQuartic, evenDiscr, evenBase, root, product, pwr,
    add, neg, mul, sq] at hc ⊢
  read_rule at hc ⊢
  obtain ⟨hc, hd⟩ := hc
  change 0 < env "c" at hc
  let Δ := -1 * (4 * env "a" * env "c")
  let s := I.root Δ 2
  have hs : I.rootDefined Δ 2 := ⟨intValue_real_two, hd.elim le_of_lt (fun h => le_of_eq h.symm)⟩
  have hc₄ : 0 < 4 * env "c" := mul_pos (by norm_num) hc
  have hU₀ : 0 ≤ s := Real.sqrt_nonneg _
  have hC : P.powDefined (4 * env "c") (-1 * env "p") := .inl hc₄
  refine ⟨(4 * env "c") ^ (-env "p"), Filter.Eventually.of_forall fun v hv => ?_⟩
  let Q := env "a" + env "c" * v ^ 4
  let U := 2 * env "c" * v ^ 2 + s
  let V := 2 * env "c" * v ^ 2 + -1 * s
  have eqQ : Q = (4 * env "c")⁻¹ * (U * V) := by
    have hSq : s ^ 2 = Δ := (SquareRootLaws.real E).sq Δ hs
    simpa only [Q, U, V, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, zero_mul, add_zero] using
      scaled_factor (b := 0) hc.ne' (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] using hSq) v
  have hU : 0 ≤ U := by
    dsimp only [U]
    linarith [mul_nonneg (show 0 ≤ 2 * env "c" by positivity) (sq_nonneg v)]
  obtain ⟨hu, hV, hEq⟩ := direct_scaled_powers E hc₄ eqQ hv.2 fun h =>
    lt_of_le_of_ne hU (fun hz => h.ne' (by rw [eqQ, ← hz, zero_mul, mul_zero]))
  refine ⟨⟨hv.1, ⟨hs, hu⟩, ⟨hs, hV⟩⟩, .inr hC, ?_, ?_⟩
  · change (4 * env "c") ^ (-1 * env "p") = _
    rw [neg_one_mul]
  · rw [← hEq]
    ring

theorem positive_even_rule_holds_real :
    CalculusRule.HoldsForAllExponentsWithHeads [] positiveEvenRule .real :=
  positive_even_for_holds_real _ _ _

end Written

end OSR.RubiExtension.Trinomials

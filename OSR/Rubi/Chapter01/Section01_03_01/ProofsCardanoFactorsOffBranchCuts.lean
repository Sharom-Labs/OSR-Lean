module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.Heads.ImaginaryUnit
public import OSR.Rubi.Chapter01.Section01_03_01.StatedRules002To018
public import OSR.Toolkit.ReductionFormula
import OSR.FractionalPower.PrincipalValues.Refutations
import OSR.Toolkit.ComplexSquareRoots
import OSR.FractionalPower.WithExt
import OSR.Rubi.Chapter01.Section01_03_01.ProofsDepressedCubicReal -- shake: keep (the rows of #5 and #16 also find the proofs over ℝ here)
import OSR.Toolkit.CardanoFactors
import OSR.Toolkit.ErrorIntegrals
import OSR.Toolkit.FactorSlope
import OSR.Toolkit.LinearCombinationRoots
import OSR.Toolkit.LogarithmicDerivative
import OSR.Toolkit.SquareRootRatio

/-!
# A cubic without a quadratic term as Cardano's linear and quadratic factors

Rubi 4.17.3.0 1.3.1 #5 and #16 write `(a + b x + d x ^ 3) ^ p` as the powers of two factors, with a locally constant factor in front. The factors contain a cube
root `u` of `z = -9 a d ^ 2 + √3 d √D`, `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`. Over ℝ and ℂ the printed rules fail, because `u` need not have a value.
The variants hold for every exponent `p`, wherever their cube root has a value: over ℂ off the cuts of the two factors, over ℝ without a cut, because there the
quadratic factor is a sum of squares:

* `OffBranchCuts`: RUBI's own answer;
* `OppositeCubeRootOffBranchCuts`: with the cube root `-(-z) ^ (1 / 3)`;
* `NegativeDiscriminantOffBranchCuts` and `NegativeDiscriminantOppositeCubeRootOffBranchCuts`, over ℂ: with `i √(-D)` in place of `√D`.
-/

@[expose] public section
noncomputable section

namespace OSR.Rubi

open OSR OSR.Calculus OSR.FractionalPower OSR.Toolkit Filter Topology

/-- `4 b ^ 3 d + 27 a ^ 2 d ^ 2` under the square root of Cardano's formula. -/
def cardanoDiscriminant : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.int 4) (.pow (.var "b") (.int 3))) (.var "d"))
    (.app2 .mul (.app2 .mul (.int 27) (.pow (.var "a") (.int 2))) (.pow (.var "d") (.int 2)))

/-- RUBI's square root of the discriminant. -/
def cardanoSquareRoot : Expr := .app2 .root cardanoDiscriminant (.int 2)

/-- `i √(-D)`, the square root of the discriminant `D` where `D` is negative. -/
def cardanoImaginarySquareRoot : Expr :=
  .app2 .mul (.head ⟨"nums1", "i"⟩ (.args [])) (.app2 .root (.app2 .mul (.int (-1)) cardanoDiscriminant) (.int 2))

/-- `-9 a d ^ 2 + √3 d s` under the cube root of Cardano's formula, with a square root `s` of `4 b ^ 3 d + 27 a ^ 2 d ^ 2`. -/
def cardanoCube (s : Expr) : Expr :=
  .app2 .add (.app2 .mul (.app2 .mul (.int (-9)) (.var "a")) (.pow (.var "d") (.int 2)))
    (.app2 .mul (.app2 .mul (.app2 .root (.int 3) (.int 2)) (.var "d")) s)

/-- The numeral `n` to the power `1 / 3`, as RUBI prints it. -/
def cubeRootOfNumeral (n : ℤ) : Expr := .pow (.int n) (.app2 .mul (.int 1) (.pow (.int 3) (.int (-1))))

/-- Cardano's linear factor with the cube root `u`. -/
def cardanoLinear (u : Expr) : Expr :=
  .app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (cubeRootOfNumeral 18) (.var "b")) (.var "d")) (.pow (.app2 .mul (.int 3) u) (.int (-1))))
    (.app2 .mul (.app2 .mul (.int (-1)) u) (.pow (cubeRootOfNumeral 18) (.int (-1))))) (.app2 .mul (.var "d") (.var "x"))

/-- Cardano's quadratic factor with the cube root `u`. -/
def cardanoQuadratic (u : Expr) : Expr :=
  .app2 .add (.app2 .add (.app2 .add (.app2 .add (.app2 .mul (.app2 .mul (.var "b") (.var "d")) (.pow (.int 3) (.int (-1))))
    (.app2 .mul (.app2 .mul (.app2 .mul (cubeRootOfNumeral 12) (.pow (.var "b") (.int 2))) (.pow (.var "d") (.int 2))) (.pow (.app2 .mul (.int 3) (.pow u (.int 2))) (.int (-1)))))
    (.app2 .mul (.pow u (.int 2)) (.pow (.app2 .mul (.int 3) (cubeRootOfNumeral 12)) (.int (-1)))))
    (.app2 .mul (.app2 .mul (.app2 .mul (.int (-1)) (.var "d"))
      (.app2 .add (.app2 .mul (.app2 .mul (.app2 .mul (cubeRootOfNumeral 2) (.var "b")) (.var "d")) (.pow (.app2 .mul (cubeRootOfNumeral 3) u) (.int (-1))))
        (.app2 .mul (.app2 .mul (.int (-1)) u) (.pow (cubeRootOfNumeral 18) (.int (-1)))))) (.var "x")))
    (.app2 .mul (.pow (.var "d") (.int 2)) (.pow (.var "x") (.int 2)))

/-- `a + b x + d x ^ 3`. -/
def cardanoCubic : Expr := .app2 .add (.app2 .add (.var "a") (.app2 .mul (.var "b") (.var "x"))) (.app2 .mul (.var "d") (.pow (.var "x") (.int 3)))

/-- The factor before the integral. -/
def cardanoFactor (u : Expr) : Expr :=
  .app2 .mul (.pow cardanoCubic (.var "p")) (.pow (.app2 .mul (.pow (cardanoLinear u) (.var "p")) (.pow (cardanoQuadratic u) (.var "p"))) (.int (-1)))

/-- The principal cube root `z ^ (1 / 3)`, as in RUBI's answer. -/
def cardanoPrincipalRoot (s : Expr) : Expr := .pow (cardanoCube s) (.pow (.int 3) (.int (-1)))

/-- The cube root `-(-z) ^ (1 / 3)`. -/
def cardanoOppositeRoot (s : Expr) : Expr := .app2 .mul (.int (-1)) (.pow (.app2 .mul (.int (-1)) (cardanoCube s)) (.pow (.int 3) (.int (-1))))

/-- `(e + f x) ^ m` in 1.3.1 #16. -/
def cardanoWeight : Expr := .pow (.app2 .add (.var "e") (.app2 .mul (.var "f") (.var "x"))) (.var "m")

/-- The integrands of 1.3.1 #5 and, with the weight, #16. -/
def cardanoBody (weighted : Bool) : Expr :=
  if weighted then .app2 .mul cardanoWeight (.pow cardanoCubic (.var "p")) else .pow cardanoCubic (.var "p")

/-- The new integrands of 1.3.1 #5 and, with the weight, #16. -/
def cardanoIntegrand (weighted : Bool) (u : Expr) : Expr :=
  if weighted then .app2 .mul (.app2 .mul cardanoWeight (.pow (cardanoLinear u) (.var "p"))) (.pow (cardanoQuadratic u) (.var "p"))
  else .app2 .mul (.pow (cardanoLinear u) (.var "p")) (.pow (cardanoQuadratic u) (.var "p"))

section
variable {𝕜 : Type} [RCLike 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What the values of `u` have to satisfy: it is a cube root of a zero of the resolvent. -/
def IsCardanoRoot (I : FieldInterpretation 𝕜) (P : PowerExtension I) (env : String → 𝕜) (u : Expr) : Prop :=
  ∃ U : 𝕜, U ≠ 0 ∧ (U ^ 3) ^ 2 + 18 * env "a" * env "d" ^ 2 * U ^ 3 = 12 * env "b" ^ 3 * env "d" ^ 3 ∧
    ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) u ∧ exprValue I P (Function.update env "x" x) u = U

/-- The value of the quadratic factor. -/
theorem cardanoQuadratic_exprValue {env : String → 𝕜} {u : Expr} {U : 𝕜} (x : 𝕜) (hU : exprValue I P (Function.update env "x" x) u = U) :
    exprValue I P (Function.update env "x" x) (cardanoQuadratic u) =
      env "b" * env "d" * 3⁻¹ + P.pow 12 (1 * 3⁻¹) * env "b" ^ 2 * env "d" ^ 2 * (3 * U ^ 2)⁻¹ + U ^ 2 * (3 * P.pow 12 (1 * 3⁻¹))⁻¹ +
        -1 * env "d" * (P.pow 2 (1 * 3⁻¹) * env "b" * env "d" * (P.pow 3 (1 * 3⁻¹) * U)⁻¹ + -1 * U * (P.pow 18 (1 * 3⁻¹))⁻¹) * x + env "d" ^ 2 * x ^ 2 := by
  simp [cardanoQuadratic, cubeRootOfNumeral, exprValue, hU]

/-- The two factors have values everywhere, their product is `d ^ 2` times the cubic, and they are a linear and a quadratic polynomial. -/
theorem cardano_factor_values (L : InterpretationLaws I P) (hlt : ∀ n : ℕ, 0 < n → I.lt 0 (n : 𝕜)) {env : String → 𝕜} {u : Expr} (hu : IsCardanoRoot I P env u) :
    (∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) (cardanoLinear u) ∧ TermIsDefined I P (Function.update env "x" x) (cardanoQuadratic u)) ∧
    (∃ s : 𝕜, ∀ x : 𝕜, exprValue I P (Function.update env "x" x) (cardanoLinear u) = s + env "d" * x) ∧
    (∃ s r : 𝕜, ∀ x : 𝕜, exprValue I P (Function.update env "x" x) (cardanoQuadratic u) = s + r * x + env "d" ^ 2 * x ^ 2) ∧
    ∀ x : 𝕜, exprValue I P (Function.update env "x" x) (cardanoLinear u) * exprValue I P (Function.update env "x" x) (cardanoQuadratic u) =
      env "d" ^ 2 * exprValue I P (Function.update env "x" x) cardanoCubic := by
  obtain ⟨U, U0, hz, hU⟩ := hu
  obtain ⟨hd, h2, h3, h12, h18⟩ := cube_roots_of_numerals L hlt
  have d2 := hd 2 two_pos; have d3 := hd 3 three_pos; have d12 := hd 12 (by norm_num); have d18 := hd 18 (by norm_num)
  norm_num only [Nat.cast_ofNat] at d2 d3 d12 d18
  have n2 := L.alg.ne_zero _ _ d2; have n3 := L.alg.ne_zero _ _ d3; have n12 := L.alg.ne_zero _ _ d12; have n18 := L.alg.ne_zero _ _ d18
  have eL (x : 𝕜) : exprValue I P (Function.update env "x" x) (cardanoLinear u) =
      P.pow 18 (1 * 3⁻¹) * env "b" * env "d" * (3 * U)⁻¹ + -1 * U * (P.pow 18 (1 * 3⁻¹))⁻¹ + env "d" * x := by
    simp [cardanoLinear, cubeRootOfNumeral, exprValue, (hU x).2]
  have eQ (x : 𝕜) := cardanoQuadratic_exprValue (I := I) (P := P) x (hU x).2
  refine ⟨fun x => ⟨?_, ?_⟩, ⟨_, eL⟩, ⟨_, _, eQ⟩, fun x => ?_⟩
  · simp_all [cardanoLinear, cubeRootOfNumeral, exprValue, TermIsDefined]
  · simp_all [cardanoQuadratic, cubeRootOfNumeral, exprValue, TermIsDefined]
  · rw [eL, eQ, cardano_factorization h2 h3 h12 h18 U0 hz]
    simp [cardanoCubic, exprValue]

/-- Where the powers of the cubic and of both factors have values, the factor before the integral has the derivative 0. -/
theorem cardano_factor_hasDerivAt (L : InterpretationLaws I P) (hlt : ∀ n : ℕ, 0 < n → I.lt 0 (n : 𝕜)) {env : String → 𝕜} {u : Expr} (hu : IsCardanoRoot I P env u)
    (hd : env "d" ≠ 0) {t : 𝕜} (d0 : P.powDefined (exprValue I P (Function.update env "x" t) cardanoCubic) (env "p"))
    (d1 : P.powDefined (exprValue I P (Function.update env "x" t) (cardanoLinear u)) (env "p"))
    (d2 : P.powDefined (exprValue I P (Function.update env "x" t) (cardanoQuadratic u)) (env "p")) :
    TermIsDefined I P (Function.update env "x" t) (.pow (cardanoLinear u) (.var "p")) ∧ TermIsDefined I P (Function.update env "x" t) (.pow (cardanoQuadratic u) (.var "p")) ∧
    TermIsDefined I P (Function.update env "x" t) (cardanoFactor u) ∧
    HasDerivAt (fun v => exprValue I P (Function.update env "x" v) (cardanoFactor u)) 0 t ∧
    exprValue I P (Function.update env "x" t) (cardanoFactor u) *
      (exprValue I P (Function.update env "x" t) (.pow (cardanoLinear u) (.var "p")) * exprValue I P (Function.update env "x" t) (.pow (cardanoQuadratic u) (.var "p"))) =
        exprValue I P (Function.update env "x" t) (.pow cardanoCubic (.var "p")) := by
  obtain ⟨hT, ⟨s, eL⟩, ⟨s', r', eQ⟩, hprod⟩ := cardano_factor_values L hlt hu
  have n1 := L.alg.ne_zero _ _ d1; have n2 := L.alg.ne_zero _ _ d2
  have hp (v : 𝕜) : Function.update env "x" v "p" = env "p" := Function.update_of_ne (by decide) _ _
  have hC (v : 𝕜) : TermIsDefined I P (Function.update env "x" v) cardanoCubic := by simp [cardanoCubic, TermIsDefined]
  refine ⟨⟨(hT t).1, trivial, .inr (by simpa only [exprValue, hp] using d1)⟩, ⟨(hT t).2, trivial, .inr (by simpa only [exprValue, hp] using d2)⟩,
    ⟨⟨hC t, trivial, .inr (by simpa only [exprValue, hp] using d0)⟩, ⟨⟨(hT t).1, trivial, .inr (by simpa only [exprValue, hp] using d1)⟩,
      ⟨(hT t).2, trivial, .inr (by simpa only [exprValue, hp] using d2)⟩⟩, fun _ => ?_⟩, ?_, ?_⟩
  · simpa only [exprValue, hp] using mul_ne_zero n1 n2
  · have h := hasDerivAt_power_ratio_of_product L (c := env "d" ^ 2) (p := env "p") (t := t) (pow_ne_zero 2 hd) hprod
      (by simp only [eL]; fun_prop) (by simp only [eQ]; fun_prop) d0 d1 d2
    simpa only [cardanoFactor, exprValue, hp, zpow_neg_one] using h
  · simp only [cardanoFactor, exprValue, hp, zpow_neg_one]
    field_simp

/-- `1 / 3` is no integer. -/
theorem inv_three_ne_int (n : ℤ) : (3⁻¹ : 𝕜) ≠ n := by
  intro h
  have h1 : ((n * 3 : ℤ) : 𝕜) = (1 : ℤ) := by push_cast; rw [← h]; norm_num
  have := Int.cast_injective h1
  omega

/-- `s` is a square root of `4 b ^ 3 d + 27 a ^ 2 d ^ 2` wherever it has a value, and it doesn't depend on `x`. -/
def IsDiscriminantRoot (I : FieldInterpretation 𝕜) (P : PowerExtension I) (s : Expr) : Prop :=
  ∀ env : String → 𝕜, TermIsDefined I P env s →
    exprValue I P env s ^ 2 = 4 * env "b" ^ 3 * env "d" + 27 * env "a" ^ 2 * env "d" ^ 2 ∧
      ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) s ∧ exprValue I P (Function.update env "x" x) s = exprValue I P env s

theorem isDiscriminantRoot_sqrt (L : InterpretationLaws I P) : IsDiscriminantRoot I P cardanoSquareRoot := fun env h => by
  simp [cardanoSquareRoot, cardanoDiscriminant, TermIsDefined, exprValue] at h ⊢
  exact ⟨L.root_sq _ h, h⟩

/-- The number under the cube root is a zero of the resolvent, and it doesn't depend on `x`. -/
theorem cardanoCube_values (L : InterpretationLaws I P) {s : Expr} (hs : IsDiscriminantRoot I P s) {env : String → 𝕜} (h : TermIsDefined I P env (cardanoCube s)) :
    exprValue I P env (cardanoCube s) ^ 2 + 18 * env "a" * env "d" ^ 2 * exprValue I P env (cardanoCube s) = 12 * env "b" ^ 3 * env "d" ^ 3 ∧
      ∀ x : 𝕜, TermIsDefined I P (Function.update env "x" x) (cardanoCube s) ∧
        exprValue I P (Function.update env "x" x) (cardanoCube s) = exprValue I P env (cardanoCube s) := by
  obtain ⟨h2, h3⟩ := hs env h.2.2
  have h1 : I.root 3 2 ^ 2 = 3 := L.root_sq _ (by simpa [TermIsDefined, exprValue] using h.2.1.1)
  have h4 : I.rootDefined 3 2 := by simpa [TermIsDefined, exprValue] using h.2.1.1
  have e : ∀ x, (Function.update env "x" x) "a" = env "a" ∧ (Function.update env "x" x) "d" = env "d" := fun x => by simp
  refine ⟨?_, fun x => ⟨?_, ?_⟩⟩
  · have h0 : exprValue I P env (cardanoCube s) = -9 * env "a" * env "d" ^ 2 + I.root 3 2 * env "d" * exprValue I P env s := by simp [cardanoCube, exprValue]
    rw [h0]
    linear_combination (env "d" ^ 2 * exprValue I P env s ^ 2) * h1 + 3 * env "d" ^ 2 * h2
  · simpa [cardanoCube, TermIsDefined, exprValue, h4] using (h3 x).1
  · simp only [cardanoCube, exprValue, (h3 x).2, (e x).1, (e x).2]

/-- The principal cube root, where it has a value. -/
theorem isCardanoRoot_principal (L : InterpretationLaws I P) {s : Expr} (hs : IsDiscriminantRoot I P s) {env : String → 𝕜} (h : TermIsDefined I P env (cardanoPrincipalRoot s)) :
    IsCardanoRoot I P env (cardanoPrincipalRoot s) := by
  have h3 : ((3 : ℤ) : 𝕜) ^ (-1 : ℤ) = 3⁻¹ := by simp
  obtain ⟨h1, -, h2⟩ := h
  have hd := h2.resolve_left fun h => let ⟨_, n, hn, _⟩ := h; inv_three_ne_int n (h3.symm.trans hn)
  change P.powDefined (exprValue I P env (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ)) at hd
  obtain ⟨hz, hx⟩ := cardanoCube_values L hs h1
  have hr := L.root_power_pow_eq_self hd 3 (by rw [h3]; push_cast; norm_num)
  refine ⟨_, L.alg.ne_zero _ _ hd, by rw [hr]; exact hz, fun x => ⟨⟨(hx x).1, by simp [TermIsDefined, exprValue], .inr ?_⟩, ?_⟩⟩
  · change P.powDefined (exprValue I P (Function.update env "x" x) (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ))
    rwa [(hx x).2]
  · change P.pow (exprValue I P (Function.update env "x" x) (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ)) = _
    rw [(hx x).2]

/-- The cube root `-(-z) ^ (1 / 3)`, where it has a value. -/
theorem isCardanoRoot_opposite (L : InterpretationLaws I P) {s : Expr} (hs : IsDiscriminantRoot I P s) {env : String → 𝕜} (h : TermIsDefined I P env (cardanoOppositeRoot s)) :
    IsCardanoRoot I P env (cardanoOppositeRoot s) := by
  have h3 : ((3 : ℤ) : 𝕜) ^ (-1 : ℤ) = 3⁻¹ := by simp
  obtain ⟨-, ⟨-, h1⟩, -, h2⟩ := h
  have hd := h2.resolve_left fun h => let ⟨_, n, hn, _⟩ := h; inv_three_ne_int n (h3.symm.trans hn)
  change P.powDefined (((-1 : ℤ) : 𝕜) * exprValue I P env (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ)) at hd
  obtain ⟨hz, hx⟩ := cardanoCube_values L hs h1
  have hr := L.root_power_pow_eq_self hd 3 (by rw [h3]; push_cast; norm_num)
  refine ⟨((-1 : ℤ) : 𝕜) * P.pow (((-1 : ℤ) : 𝕜) * exprValue I P env (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ)),
    mul_ne_zero (by simp) (L.alg.ne_zero _ _ hd), ?_, fun x => ⟨⟨trivial, ⟨trivial, (hx x).1⟩, by simp [TermIsDefined, exprValue], .inr ?_⟩, ?_⟩⟩
  · rw [mul_pow, hr]; push_cast; linear_combination hz
  · change P.powDefined (((-1 : ℤ) : 𝕜) * exprValue I P (Function.update env "x" x) (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ))
    rwa [(hx x).2]
  · change ((-1 : ℤ) : 𝕜) * P.pow (((-1 : ℤ) : 𝕜) * exprValue I P (Function.update env "x" x) (cardanoCube s)) (((3 : ℤ) : 𝕜) ^ (-1 : ℤ)) = _
    rw [(hx x).2]

/-- The integrand gives the power of the cubic a value. -/
theorem cardanoBody_powDefined {w : Bool} {env : String → 𝕜} {t : 𝕜} (h : TermIsDefined I P (Function.update env "x" t) (cardanoBody w)) :
    P.powDefined (exprValue I P (Function.update env "x" t) cardanoCubic) (env "p") := by
  have hp : Function.update env "x" t "p" = env "p" := Function.update_of_ne (by decide) _ _
  have h1 : TermIsDefined I P (Function.update env "x" t) (.pow cardanoCubic (.var "p")) := by
    cases w
    · exact h
    · exact h.2
  simpa only [exprValue, hp, Expr.closed, Bool.false_eq_true, false_and, false_or] using h1.2.2

/-- The new integrand and the factor before it, where the two powers have values. -/
theorem cardano_reduction_at (L : InterpretationLaws I P) (hlt : ∀ n : ℕ, 0 < n → I.lt 0 (n : 𝕜)) (w : Bool) {env : String → 𝕜} {u : Expr} (hu : IsCardanoRoot I P env u)
    (hd : env "d" ≠ 0) {t : 𝕜} (hF : TermIsDefined I P (Function.update env "x" t) (cardanoBody w))
    (d1 : P.powDefined (exprValue I P (Function.update env "x" t) (cardanoLinear u)) (env "p"))
    (d2 : P.powDefined (exprValue I P (Function.update env "x" t) (cardanoQuadratic u)) (env "p")) :
    TermIsDefined I P (Function.update env "x" t) (cardanoIntegrand w u) ∧ TermIsDefined I P (Function.update env "x" t) (cardanoFactor u) ∧
      HasDerivAt (fun v => exprValue I P (Function.update env "x" v) (cardanoFactor u)) 0 t ∧
      exprValue I P (Function.update env "x" t) (cardanoFactor u) * exprValue I P (Function.update env "x" t) (cardanoIntegrand w u) =
        exprValue I P (Function.update env "x" t) (cardanoBody w) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := cardano_factor_hasDerivAt L hlt hu hd (cardanoBody_powDefined hF) d1 d2
  cases w
  · exact ⟨⟨g1, g2⟩, g3, g4, g5⟩
  · refine ⟨⟨⟨hF.1, g1⟩, g2⟩, g3, g4, ?_⟩
    change _ * (exprValue I P _ cardanoWeight * exprValue I P _ (.pow (cardanoLinear u) (.var "p")) * exprValue I P _ (.pow (cardanoQuadratic u) (.var "p"))) =
      exprValue I P _ cardanoWeight * exprValue I P _ (.pow cardanoCubic (.var "p"))
    rw [← g5]; ring

end

/-- Over ℝ both factors have the powers that the cubic has: the quadratic one is a sum of squares. -/
theorem cardano_powers_defined_real (E : HeadInterpretation ℝ) {env : String → ℝ} {u : Expr}
    (hu : IsCardanoRoot (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u) (hd : env "d" ≠ 0) {t p : ℝ}
    (h : (PowerExtension.realWithHeads E).powDefined (exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) cardanoCubic) p) :
    (PowerExtension.realWithHeads E).powDefined (exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) (cardanoLinear u)) p ∧
      (PowerExtension.realWithHeads E).powDefined (exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) (cardanoQuadratic u)) p := by
  have L := InterpretationLaws.realWithHeads E
  have hlt : ∀ n : ℕ, 0 < n → (FieldInterpretation.real.withHeadInterpretation E).lt 0 (n : ℝ) := fun n hn => Nat.cast_pos.2 hn
  have hprod := (cardano_factor_values L hlt hu).2.2.2 t
  obtain ⟨U, U0, -, hU⟩ := hu
  obtain ⟨-, h2, h3, h12, h18⟩ := cube_roots_of_numerals L hlt
  have hQ : 0 ≤ exprValue (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) (Function.update env "x" t) (cardanoQuadratic u) := by
    rw [cardanoQuadratic_exprValue t (hU t).2]
    exact cardano_quadratic_nonneg h2 h3 h12 h18 U0 t
  have hd2 : 0 < env "d" ^ 2 := by positivity
  have h0 := L.pow.ne_zero _ _ h
  have hne := mul_ne_zero_iff.1 (hprod ▸ mul_ne_zero hd2.ne' h0)
  have hQ' := lt_of_le_of_ne hQ hne.2.symm
  rcases h with h | ⟨-, k, hk⟩
  · exact ⟨.inl (pos_of_mul_pos_left (hprod ▸ mul_pos hd2 h) hQ), .inl hQ'⟩
  · exact ⟨.inr ⟨hne.1, k, hk⟩, .inl hQ'⟩

/-- The two rules over ℝ, without a cut. -/
theorem cardano_reduction_real (E : HeadInterpretation ℝ) (w : Bool) (u : Expr) (hn : containsNoIntegral ["I1"] (cardanoFactor u) = true)
    (hu : ∀ env : String → ℝ, TermIsDefined (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u →
      IsCardanoRoot (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) env u) :
    ReductionHoldsForAllExponents (FieldInterpretation.real.withHeadInterpretation E) (PowerExtension.realWithHeads E) "x" [.ne (.var "d") (.int 0), .defined u]
      (cardanoBody w) (.app2 .mul (cardanoFactor u) (.var "I1")) [("I1", cardanoIntegrand w u)] := by
  have L := InterpretationLaws.realWithHeads E
  refine L.reduction_holds_of_factor_derivative_zero ⟨by decide, hn⟩ fun env hc t hF => ?_
  have hd : env "d" ≠ 0 := by simpa [exprValue] using hc.1.2.2
  have hr := hu env ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc.2.1)
  obtain ⟨d1, d2⟩ := cardano_powers_defined_real E hr hd (cardanoBody_powDefined hF.self_of_nhds)
  obtain ⟨g1, g2⟩ := cardano_reduction_at L (fun n hn => Nat.cast_pos.2 hn) w hr hd hF.self_of_nhds d1 d2
  exact ⟨⟨g1, trivial⟩, g2⟩

/-- Over ℂ `i √(-D)` is a square root of `D`. -/
theorem isDiscriminantRoot_imaginary (E : HeadInterpretation ℂ) (hE : E.Admits HeadSemantics.complex [Heads.imaginaryUnit]) :
    IsDiscriminantRoot (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) cardanoImaginarySquareRoot := fun env h => by
  obtain ⟨hi, hi'⟩ := imaginaryUnit_complex (List.mem_singleton_self Heads.imaginaryUnit) hE
  replace hi : (FieldInterpretation.complex.withHeadInterpretation E).ext.head ⟨"nums1", "i"⟩ [] = Complex.I := hi
  simp [cardanoImaginarySquareRoot, cardanoDiscriminant, TermIsDefined, exprValue, evalWithPowers, evalArgumentsWithPowers, DefinedWithPowers, DefinedArgumentsWithPowers, hi] at h ⊢
  refine ⟨?_, h⟩
  have h1 := (InterpretationLaws.complexWithHeads E).root_sq _ h.2
  rw [mul_pow, Complex.I_sq, h1]; ring

/-- The two rules over ℂ, off the cuts of both factors. -/
theorem cardano_holds_complex {hs : List HeadSemantics} (hsup : AllHeadsHaveMeaning HeadSemantics.complex hs) (r : CalculusRule) (w : Bool) (u : Expr) (hn : containsNoIntegral ["I1"] (cardanoFactor u) = true)
    (hu : ∀ E : HeadInterpretation ℂ, E.Admits HeadSemantics.complex hs → ∀ (env : String → ℂ), TermIsDefined (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env u →
      IsCardanoRoot (FieldInterpretation.complex.withHeadInterpretation E) (PowerExtension.complexWithHeads E) env u)
    (hr : r.shape = .antiderivRec ∧ r.x = "x" ∧ r.excluded = [] ∧ r.result = .app2 .mul (cardanoFactor u) (.var "I1") ∧ r.integrals = [("I1", cardanoIntegrand w u)])
    (hb : r.body = cardanoBody w) (hc : r.conditions = [.ne (.var "d") (.int 0), .defined u]) (hcut : r.offCutComplex = [cardanoLinear u, cardanoQuadratic u]) :
    r.HoldsOffAllCutsWithHeads hs .complex := by
  refine holdsOffAllCutsWithHeads_awayFromBranchCuts_locally_constant_factor hr ⟨by decide, hn⟩ (by simp [hcut]) hsup fun E hE env hc' t hF => ?_
  have L := InterpretationLaws.complexWithHeads E
  have hlt : ∀ n : ℕ, 0 < n → (FieldInterpretation.complex.withHeadInterpretation E).lt 0 (n : ℂ) := fun n hn => by
    refine ⟨?_, ?_, ?_⟩ <;> simp [hn]
  rw [hc] at hc'
  rw [hb] at hF ⊢
  rw [hcut]
  have hd : env "d" ≠ 0 := by simpa [exprValue] using hc'.1.2.2
  have hR := hu E hE env ((L.evalWithPowers_eq_exprValue_and_defined_iff _ _).2.1 hc'.2.1)
  obtain ⟨hT, ⟨s, eL⟩, ⟨s', r', eQ⟩, -⟩ := cardano_factor_values L hlt hR
  refine ⟨?_, fun hcuts => ?_⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨.of_forall fun v => (hT v).1, (((HasNonzeroDerivativeNear.var t).const_mul hd).const_add s).congr fun v => eL v⟩,
      .of_forall fun v => (hT v).2, hasNonzeroDerivativeNear_of_quadratic (pow_ne_zero 2 hd) eQ⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hcuts
    exact cardano_reduction_at L hlt w hR hd hF.self_of_nhds (.inl hcuts.1) (.inl hcuts.2)

/-- RUBI's own answer, wherever its cube root has a value: `z = -9 a d ^ 2 + √3 d √D` with `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2` is positive over ℝ, off the negative real axis over ℂ.
Over ℂ the cuts of the two factors are left out. -/
def rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts : CalculusRule := { rubi01_03_01Rule005CubicPowerRewriting with
  id := rubi01_03_01Rule005CubicPowerRewriting.id ++ "OffBranchCuts"
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoPrincipalRoot cardanoSquareRoot)]
  offCutComplex := [cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot), cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #5, for every exponent, where RUBI's cube root has a value; over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads : List HeadSemantics := []

theorem rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts_holds_real : rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads], fun E _ =>
    cardano_reduction_real E false (cardanoPrincipalRoot cardanoSquareRoot) (by decide) fun _ =>
      isCardanoRoot_principal (InterpretationLaws.realWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E))⟩

theorem rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts.heads]) rubi01_03_01Rule005CubicPowerRewritingOffBranchCuts false (cardanoPrincipalRoot cardanoSquareRoot) (by decide)
    (fun E _ _ => isCardanoRoot_principal (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- RUBI's answer with the cube root `-(-z) ^ (1 / 3)` of `z = -9 a d ^ 2 + √3 d √D`, `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`: for negative `z` over ℝ, for `z` off the positive real axis over ℂ. -/
def rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts : CalculusRule := { rubi01_03_01Rule005CubicPowerRewriting with
  id := rubi01_03_01Rule005CubicPowerRewriting.id ++ "OppositeCubeRootOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoOppositeRoot cardanoSquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand false (cardanoOppositeRoot cardanoSquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoOppositeRoot cardanoSquareRoot)]
  offCutComplex := [cardanoLinear (cardanoOppositeRoot cardanoSquareRoot), cardanoQuadratic (cardanoOppositeRoot cardanoSquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #5, for every exponent, with the cube root -(-z)^(1/3) in place of z^(1/3); over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads : List HeadSemantics := []

theorem rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_real : rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads], fun E _ =>
    cardano_reduction_real E false (cardanoOppositeRoot cardanoSquareRoot) (by decide) fun _ =>
      isCardanoRoot_opposite (InterpretationLaws.realWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E))⟩

theorem rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts.heads]) rubi01_03_01Rule005CubicPowerRewritingOppositeCubeRootOffBranchCuts false (cardanoOppositeRoot cardanoSquareRoot) (by decide)
    (fun E _ _ => isCardanoRoot_opposite (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- RUBI's answer with `i √(-D)` for the square root of `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`, which has no value where `D` is negative. Real cubics with three real roots are such a case. -/
def rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts : CalculusRule := { rubi01_03_01Rule005CubicPowerRewriting with
  id := rubi01_03_01Rule005CubicPowerRewriting.id ++ "NegativeDiscriminantOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoPrincipalRoot cardanoImaginarySquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand false (cardanoPrincipalRoot cardanoImaginarySquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoPrincipalRoot cardanoImaginarySquareRoot)]
  offCutComplex := [cardanoLinear (cardanoPrincipalRoot cardanoImaginarySquareRoot), cardanoQuadratic (cardanoPrincipalRoot cardanoImaginarySquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #5, for every exponent, with i Sqrt[-D] as the square root of the discriminant D; over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads, Heads.imaginaryUnit]) rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOffBranchCuts false (cardanoPrincipalRoot cardanoImaginarySquareRoot) (by decide)
    (fun E hE _ => isCardanoRoot_principal (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_imaginary E hE)) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- With `i √(-D)` for the square root of `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`, and the cube root `-(-z) ^ (1 / 3)` of `z = -9 a d ^ 2 + √3 d i √(-D)`. -/
def rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts : CalculusRule := { rubi01_03_01Rule005CubicPowerRewriting with
  id := rubi01_03_01Rule005CubicPowerRewriting.id ++ "NegativeDiscriminantOppositeCubeRootOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoOppositeRoot cardanoImaginarySquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand false (cardanoOppositeRoot cardanoImaginarySquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoOppositeRoot cardanoImaginarySquareRoot)]
  offCutComplex := [cardanoLinear (cardanoOppositeRoot cardanoImaginarySquareRoot), cardanoQuadratic (cardanoOppositeRoot cardanoImaginarySquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #5, for every exponent, with i Sqrt[-D] as the square root of the discriminant D and the cube root -(-z)^(1/3); over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads, Heads.imaginaryUnit]) rubi01_03_01Rule005CubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts false (cardanoOppositeRoot cardanoImaginarySquareRoot) (by decide)
    (fun E hE _ => isCardanoRoot_opposite (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_imaginary E hE)) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- RUBI's own answer, wherever its cube root has a value: `z = -9 a d ^ 2 + √3 d √D` with `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2` is positive over ℝ, off the negative real axis over ℂ.
Over ℂ the cuts of the two factors are left out. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts : CalculusRule := { rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting with
  id := rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.id ++ "OffBranchCuts"
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoPrincipalRoot cardanoSquareRoot)]
  offCutComplex := [cardanoLinear (cardanoPrincipalRoot cardanoSquareRoot), cardanoQuadratic (cardanoPrincipalRoot cardanoSquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #16, for every exponent, where RUBI's cube root has a value; over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads : List HeadSemantics := []

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts_holds_real : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads], fun E _ =>
    cardano_reduction_real E true (cardanoPrincipalRoot cardanoSquareRoot) (by decide) fun _ =>
      isCardanoRoot_principal (InterpretationLaws.realWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E))⟩

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts.heads]) rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOffBranchCuts true (cardanoPrincipalRoot cardanoSquareRoot) (by decide)
    (fun E _ _ => isCardanoRoot_principal (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- RUBI's answer with the cube root `-(-z) ^ (1 / 3)` of `z = -9 a d ^ 2 + √3 d √D`, `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`: for negative `z` over ℝ, for `z` off the positive real axis over ℂ. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts : CalculusRule := { rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting with
  id := rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.id ++ "OppositeCubeRootOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoOppositeRoot cardanoSquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand true (cardanoOppositeRoot cardanoSquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoOppositeRoot cardanoSquareRoot)]
  offCutComplex := [cardanoLinear (cardanoOppositeRoot cardanoSquareRoot), cardanoQuadratic (cardanoOppositeRoot cardanoSquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #16, for every exponent, with the cube root -(-z)^(1/3) in place of z^(1/3); over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads : List HeadSemantics := []

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_real : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsForAllExponentsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .real :=
  ⟨by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads], fun E _ =>
    cardano_reduction_real E true (cardanoOppositeRoot cardanoSquareRoot) (by decide) fun _ =>
      isCardanoRoot_opposite (InterpretationLaws.realWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.realWithHeads E))⟩

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts.heads]) rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingOppositeCubeRootOffBranchCuts true (cardanoOppositeRoot cardanoSquareRoot) (by decide)
    (fun E _ _ => isCardanoRoot_opposite (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_sqrt (InterpretationLaws.complexWithHeads E)))
    ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- RUBI's answer with `i √(-D)` for the square root of `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`, which has no value where `D` is negative. Real cubics with three real roots are such a case. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts : CalculusRule := { rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting with
  id := rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.id ++ "NegativeDiscriminantOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoPrincipalRoot cardanoImaginarySquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand true (cardanoPrincipalRoot cardanoImaginarySquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoPrincipalRoot cardanoImaginarySquareRoot)]
  offCutComplex := [cardanoLinear (cardanoPrincipalRoot cardanoImaginarySquareRoot), cardanoQuadratic (cardanoPrincipalRoot cardanoImaginarySquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #16, for every exponent, with i Sqrt[-D] as the square root of the discriminant D; over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts.heads, Heads.imaginaryUnit]) rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOffBranchCuts true (cardanoPrincipalRoot cardanoImaginarySquareRoot) (by decide)
    (fun E hE _ => isCardanoRoot_principal (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_imaginary E hE)) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- With `i √(-D)` for the square root of `D = 4 b ^ 3 d + 27 a ^ 2 d ^ 2`, and the cube root `-(-z) ^ (1 / 3)` of `z = -9 a d ^ 2 + √3 d i √(-D)`. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts : CalculusRule := { rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting with
  id := rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.id ++ "NegativeDiscriminantOppositeCubeRootOffBranchCuts"
  result := .app2 .mul (cardanoFactor (cardanoOppositeRoot cardanoImaginarySquareRoot)) (.var "I1")
  integrals := [("I1", cardanoIntegrand true (cardanoOppositeRoot cardanoImaginarySquareRoot))]
  conditions := [.ne (.var "d") (.int 0), .defined (cardanoOppositeRoot cardanoImaginarySquareRoot)]
  offCutComplex := [cardanoLinear (cardanoOppositeRoot cardanoImaginarySquareRoot), cardanoQuadratic (cardanoOppositeRoot cardanoImaginarySquareRoot)]
  description := "Rubi 4.17.3.0 1.3.1 #16, for every exponent, with i Sqrt[-D] as the square root of the discriminant D and the cube root -(-z)^(1/3); over ℂ off the cuts of the two factors" }

/-- The heads `rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts` uses, with their registered meanings. -/
def rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads : List HeadSemantics := [Heads.imaginaryUnit]

theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts_holds_off_all_cuts : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.HoldsOffAllCutsWithHeads rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads .complex :=
  cardano_holds_complex (by simp [AllHeadsHaveMeaning, rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts.heads, Heads.imaginaryUnit]) rubi01_03_01Rule016LinearPowerTimesCubicPowerRewritingNegativeDiscriminantOppositeCubeRootOffBranchCuts true (cardanoOppositeRoot cardanoImaginarySquareRoot) (by decide)
    (fun E hE _ => isCardanoRoot_opposite (InterpretationLaws.complexWithHeads E) (isDiscriminantRoot_imaginary E hE)) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl

/-- `3 / 2` is no integer. -/
theorem three_halves_ne_int (k : ℤ) : intValue? (3 / 2 : ℂ) ≠ some k := fun h => by
  have h1 := (intValue?_eq_some_iff _ _).1 h
  have h2 : ((k * 2 : ℤ) : ℂ) = (3 : ℤ) := by push_cast; rw [← h1]; norm_num
  have := Int.cast_injective h2
  omega

/-- `a = 1`, `b = -1`, `d = 1` and `p = 3 / 2`. The other parameters are 1. -/
def cardanoComplexSample : String → ℂ := fun s => if s = "b" then -1 else if s = "p" then 3 / 2 else 1

/-- With `a = d = 1` and `b = -1` the number under the cube root is negative: it is `-9 + √69` or `-9 - √69`. -/
theorem cardano_cube_root_not_defined {env : String → ℂ} (ha : env "a" = 1) (hb : env "b" = -1) (hd : env "d" = 1) :
    ¬ TermIsDefined FieldInterpretation.complex PowerExtension.complex env (cardanoPrincipalRoot cardanoSquareRoot) := by
  intro h
  have h3 : ((3 : ℤ) : ℂ) ^ (-1 : ℤ) = 3⁻¹ := by simp
  obtain ⟨h1, -, h2⟩ := h
  have hz := (cardanoCube_values InterpretationLaws.complex (isDiscriminantRoot_sqrt InterpretationLaws.complex) h1).1
  rw [ha, hb, hd] at hz
  have hs : ((√69 : ℝ) : ℂ) ^ 2 = 69 := by rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt : √69 < 9 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have h4 : ∃ r : ℝ, r ≤ 0 ∧ exprValue FieldInterpretation.complex PowerExtension.complex env (cardanoCube cardanoSquareRoot) = r := by
    have h5 : (exprValue FieldInterpretation.complex PowerExtension.complex env (cardanoCube cardanoSquareRoot) + 9 - (√69 : ℝ)) *
        (exprValue FieldInterpretation.complex PowerExtension.complex env (cardanoCube cardanoSquareRoot) + 9 + (√69 : ℝ)) = 0 := by linear_combination hz - hs
    rcases mul_eq_zero.1 h5 with h5 | h5
    · exact ⟨-9 + √69, by linarith, by push_cast; linear_combination h5⟩
    · exact ⟨-9 - √69, by have := Real.sqrt_nonneg 69; linarith, by push_cast; linear_combination h5⟩
  obtain ⟨r, hr, e⟩ := h4
  have hd := h2.resolve_left fun h => let ⟨_, n, hn, _⟩ := h; inv_three_ne_int n (h3.symm.trans hn)
  rcases hd with hd | ⟨-, n, hn⟩
  · rw [e, Complex.ofReal_mem_slitPlane] at hd
    exact absurd hd (not_lt.2 hr)
  · exact inv_three_ne_int n (h3.symm.trans hn)

/-- Neither printed rule holds over ℂ: near 0 the integrand has a value, and RUBI's cube root has none. -/
theorem cardano_complex_sample_refutes (w : Bool) {cs : List Condition}
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers FieldInterpretation.complex PowerExtension.complex cardanoComplexSample c) :
    ¬ ReductionHoldsForAllExponents FieldInterpretation.complex PowerExtension.complex "x" cs (cardanoBody w)
      (.app2 .mul (cardanoFactor (cardanoPrincipalRoot cardanoSquareRoot)) (.var "I1")) [("I1", cardanoIntegrand w (cardanoPrincipalRoot cardanoSquareRoot))] := by
  apply not_reductionHoldsForAllExponents_of_result_not_defined cardanoComplexSample 0 hc
  · have h1 : ∀ᶠ v : ℂ in 𝓝 0, 1 + -1 * v + 1 * v ^ 3 ∈ Complex.slitPlane :=
      ContinuousAt.eventually_mem (by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    have h2 : ∀ᶠ v : ℂ in 𝓝 0, 1 + 1 * v ∈ Complex.slitPlane :=
      ContinuousAt.eventually_mem (by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by simp))
    filter_upwards [h1, h2] with v h1 h2
    rw [(InterpretationLaws.complex.evalWithPowers_eq_exprValue_and_defined_iff _ _).2]
    have g : TermIsDefined FieldInterpretation.complex PowerExtension.complex (Function.update cardanoComplexSample "x" v) (.pow cardanoCubic (.var "p")) := by
      refine ⟨by simp [cardanoCubic, TermIsDefined], trivial, .inr (.inl ?_)⟩
      simpa [cardanoCubic, exprValue, cardanoComplexSample] using h1
    cases w
    · exact g
    · refine ⟨⟨by simp [TermIsDefined], trivial, .inr (.inl ?_)⟩, g⟩
      simpa [exprValue, cardanoComplexSample] using h2
  · intro Φ h
    rw [(InterpretationLaws.complex.evalWithPowers_eq_exprValue_and_defined_iff _ _).2] at h
    have h1 := h.1.2.1.1.1.1.1.2.1.2
    exact cardano_cube_root_not_defined (by simp [assignmentWithIntegralValues, cardanoComplexSample]) (by simp [assignmentWithIntegralValues, cardanoComplexSample])
      (by simp [assignmentWithIntegralValues, cardanoComplexSample]) h1

/-- With `a = 1`, `b = -1`, `d = 1` and `p = 3 / 2` the integrand has the value 1 at 0. RUBI's cube root is that of `-9 + √69`, which is negative, so it has no value. -/
theorem rubi01_03_01Rule005CubicPowerRewriting_not_holds_off_all_cuts : ¬ rubi01_03_01Rule005CubicPowerRewriting.HoldsOffAllCuts .complex := by
  refine cardano_complex_sample_refutes false fun c hc => ?_
  simp only [rubi01_03_01Rule005CubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;>
    norm_num [three_halves_ne_int, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, cardanoComplexSample]

/-- The same example with `(1 + x) ^ 1` in front: `a = d = e = f = m = 1`, `b = -1`, `p = 3 / 2` and `x = 0`. -/
theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_not_holds_off_all_cuts :
    ¬ rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.HoldsOffAllCuts .complex := by
  refine cardano_complex_sample_refutes true fun c hc => ?_
  simp only [rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [three_halves_ne_int, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, FieldInterpretation.complex, PowerExtension.complex, cardanoComplexSample]

private def cardanoLinearCutSample (s : String) : ℂ :=
  if s = "a" then -1 - Complex.I else if s = "b" then 3 * Complex.I else if s = "p" then 3 / 2 else 1

private theorem cardano_sample_discriminant :
    4 * (3 * Complex.I) ^ 3 + 27 * (-1 - Complex.I) ^ 2 = -54 * Complex.I := by
  apply Complex.ext <;> norm_num [pow_succ, Complex.mul_re, Complex.mul_im]

private theorem cardano_sample_radicand :
    -9 * (-1 - Complex.I) + ComplexFunctions.sqrt 3 * ComplexFunctions.sqrt (-54 * Complex.I) = 18 := by
  let R := ComplexFunctions.sqrt (3 : ℂ)
  have hR : R ^ 2 = 3 := Complex.cpow_ofNat_inv_pow 3 2
  have hs : (3 * R * (1 - Complex.I)) ^ 2 = -54 * Complex.I := by
    have he : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      apply Complex.ext <;> norm_num [pow_two, Complex.mul_re, Complex.mul_im]
    rw [mul_pow, mul_pow, hR, he]
    ring
  have hpos : 0 < (3 * R * (1 - Complex.I)).re := by
    norm_num [R, complex_sqrt_three, Complex.mul_re, Complex.mul_im]
  rw [show ComplexFunctions.sqrt (-54 * Complex.I) = 3 * R * (1 - Complex.I) by
    rw [← hs]; exact Complex.sq_cpow_two_inv hpos]
  change -9 * (-1 - Complex.I) + R * (3 * R * (1 - Complex.I)) = 18
  linear_combination 3 * (1 - Complex.I) * hR

private theorem cardano_sample_discriminant_mul :
    4 * (3 * Complex.I * (3 * Complex.I) * (3 * Complex.I)) +
      27 * ((-1 - Complex.I) * (-1 - Complex.I)) = -(54 * Complex.I) := by
  simpa only [pow_succ, pow_zero, one_mul, neg_mul] using cardano_sample_discriminant

private theorem cardano_sample_radicand_neg :
    -(9 * (-1 - Complex.I)) + ComplexFunctions.sqrt 3 * ComplexFunctions.sqrt (-(54 * Complex.I)) = 18 := by
  simpa only [neg_mul] using cardano_sample_radicand

private theorem cardano_cut_body (w : Bool) :
    ∀ᶠ x in 𝓝 (-Complex.I), DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none)
      (PowerExtension.complexWithHeads .none) (Function.update cardanoLinearCutSample "x" x) (cardanoBody w) := by
  have h1 : ∀ᶠ v : ℂ in 𝓝 (-Complex.I), -1 - Complex.I + (3 * Complex.I) * v + v ^ 3 ∈ Complex.slitPlane :=
    ContinuousAt.eventually_mem (by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by
      norm_num [Complex.mem_slitPlane_iff, pow_succ, Complex.mul_re, Complex.mul_im]))
  have h2 : ∀ᶠ v : ℂ in 𝓝 (-Complex.I), 1 + v ∈ Complex.slitPlane :=
    ContinuousAt.eventually_mem (by fun_prop) (Complex.isOpen_slitPlane.mem_nhds (by norm_num [Complex.mem_slitPlane_iff]))
  filter_upwards [h1, h2] with v h1 h2
  cases w <;> norm_num [cardanoBody, cardanoCubic, cardanoWeight, cardanoLinearCutSample, DefinedWithPowers,
    evalWithPowers, PowerExtension.complexWithHeads, Complex.cpow_ofNat, h1, h2]

private theorem cardano_cut_residual (w : Bool) :
    ¬DefinedWithPowers (FieldInterpretation.complex.withHeadInterpretation .none) (PowerExtension.complexWithHeads .none)
      (Function.update cardanoLinearCutSample "x" (-Complex.I)) (cardanoIntegrand w (cardanoPrincipalRoot cardanoSquareRoot)) := by
  intro h
  have hf : (18 : ℂ) ^ ((3 : ℂ)⁻¹) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl (by norm_num))
  have he : (18 : ℂ) ^ ((3 : ℂ)⁻¹) * (3 * Complex.I) * (3 * (18 : ℂ) ^ ((3 : ℂ)⁻¹))⁻¹ +
      -((18 : ℂ) ^ ((3 : ℂ)⁻¹) * ((18 : ℂ) ^ ((3 : ℂ)⁻¹))⁻¹) + -Complex.I = -1 := by
    field_simp [hf]
    ring
  have he' : (18 : ℂ) ^ (1 / 3 : ℂ) * (3 * Complex.I) * (3 * (18 : ℂ) ^ (1 / 3 : ℂ))⁻¹ +
      -((18 : ℂ) ^ (1 / 3 : ℂ) * ((18 : ℂ) ^ (1 / 3 : ℂ))⁻¹) + -Complex.I = -1 := by simpa only [one_div] using he
  cases w <;> norm_num [cardanoIntegrand, cardanoLinear, cardanoDiscriminant, cardanoSquareRoot, cardanoPrincipalRoot,
    cardanoCube, cardanoLinearCutSample, cubeRootOfNumeral, DefinedWithPowers, evalWithPowers, Function.update,
    FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
    Complex.cpow_ofNat, Complex.cpow_neg_one, cardano_sample_discriminant, cardano_sample_radicand_neg, he', three_halves_ne_int] at h
  all_goals
    have hn : ¬∃ k : ℤ, (3 / 2 : ℂ) = ↑k := fun ⟨k, hk⟩ =>
      three_halves_ne_int k ((intValue?_eq_some_iff _ _).2 hk)
    simp_all [Complex.mem_slitPlane_iff]
    norm_num at h

/-- At `a = -1 - i`, `b = 3i`, `d = 1`, `p = 3/2`, and `x = -i`, the cubic
is `2` but its printed varying linear factor is `-1`. -/
theorem rubi01_03_01Rule005CubicPowerRewriting_not_holds_complex :
    ¬rubi01_03_01Rule005CubicPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  have hK : rubi01_03_01Rule005CubicPowerRewriting.ConstantsAreOffCuts .none cardanoLinearCutSample := by
    constants_off_cuts [rubi01_03_01Rule005CubicPowerRewriting, cardanoLinearCutSample, Complex.cpow_ofNat, Complex.cpow_neg_one,
      cardano_sample_discriminant, Complex.mem_slitPlane_iff, Complex.mul_im]
    have hs := cardano_sample_radicand_neg
    rw [← cardano_sample_discriminant_mul] at hs
    have hre := congrArg Complex.re hs
    norm_num [Complex.mul_re] at hre
    exact Or.inl (Or.inl (by linarith))
  have hc : ∀ c ∈ rubi01_03_01Rule005CubicPowerRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none)
      (PowerExtension.complexWithHeads .none) cardanoLinearCutSample c := by
    intro c hc
    simp only [rubi01_03_01Rule005CubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;>
      norm_num [three_halves_ne_int, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        cardanoLinearCutSample, cardano_sample_discriminant, Complex.cpow_ofNat]
  exact cardano_cut_residual false (((h.reduction_at rfl cardanoLinearCutSample hK hc (-Complex.I) (cardano_cut_body false)).1 _
    List.mem_cons_self).self_of_nhds)

/-- At `a = -1 - i`, `b = 3i`, `d = 1`, `p = 3/2`, and `x = -i`, the cubic
is `2` but its printed varying linear factor is `-1`. -/
theorem rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting_not_holds_complex :
    ¬rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.HoldsForAllExponents .complex := by
  intro h
  have hK : rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.ConstantsAreOffCuts .none cardanoLinearCutSample := by
    constants_off_cuts [rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, cardanoLinearCutSample, Complex.cpow_ofNat, Complex.cpow_neg_one,
      cardano_sample_discriminant, Complex.mem_slitPlane_iff, Complex.mul_im]
    have hs := cardano_sample_radicand_neg
    rw [← cardano_sample_discriminant_mul] at hs
    have hre := congrArg Complex.re hs
    norm_num [Complex.mul_re] at hre
    exact Or.inl (Or.inl (by linarith))
  have hc : ∀ c ∈ rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting.conditions, ConditionHoldsWithPowers (FieldInterpretation.complex.withHeadInterpretation .none)
      (PowerExtension.complexWithHeads .none) cardanoLinearCutSample c := by
    intro c hc
    simp only [rubi01_03_01Rule016LinearPowerTimesCubicPowerRewriting, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [three_halves_ne_int, ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers,
        FieldInterpretation.complex, FieldInterpretation.withHeadInterpretation, PowerExtension.complexWithHeads,
        cardanoLinearCutSample, cardano_sample_discriminant, Complex.cpow_ofNat]
    intro hz
    have hr := congrArg Complex.re hz
    norm_num at hr
  exact cardano_cut_residual true (((h.reduction_at rfl cardanoLinearCutSample hK hc (-Complex.I) (cardano_cut_body true)).1 _
    List.mem_cons_self).self_of_nhds)

end OSR.Rubi

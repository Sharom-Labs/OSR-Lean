module

public import OSR.Core.Catalog
public import OSR.Rewrite
public import OSR.Termination
import Lean.Meta.Tactic.Simp.BuiltinSimprocs.Int
import Mathlib.Data.String.Basic

@[expose] public section

/-!
# Algebra

Migration of `OpenSymbolicRules/Algebra` at commit
`e8152ba57aa7a10a270a1e9ed16f75bede335ad1`: all 20 rules.

Changes of representation relative to OSR v0.1, none of which changes the
mathematical statement:

* `Log` and `Exp` become `transc1#ln` and `transc1#exp`;
* `PositiveQ a` becomes the condition `a > 0` (`relation1#gt`), `NonzeroQ x`
  becomes `x ≠ 0` (`relation1#neq`), `IntegerQ p` becomes `p ∈ ℤ`
  (`set1#in` with `setname1#Z`);
* `Power` becomes `arith1#power`, which the fragment interprets for integer
  exponents only: rules with a symbolic exponent (`1^x`, `log(a^b)`) apply
  where the exponent is an integer.

`relation1#gt` holds over ℂ between real values only, and the
logarithm-of-a-product rule is proved over ℝ only.

Four square-root rules are authored in OSR rather than migrated, with the real
principal square root (`arith1#root` with index 2): `sqrt(a^2) ⟶ a` for `a ≥ 0`,
`sqrt(a^2) ⟶ |a|` (`arith1#abs`), `(sqrt a)^2 ⟶ a` for `a ≥ 0` and
`sqrt(a b) ⟶ sqrt a sqrt b` for `a, b ≥ 0`. They are stated over ℝ only: over ℂ
their conditions (`relation1#geq`) have no interpretation, and `sqrt(a^2) ⟶ |a|` fails
(`arith1#root` is the principal square root off its cut, `arith1#abs` the modulus);
the engine is proved sound over ℂ without that rule.
-/

namespace OSR.Algebra

open OSR

abbrev variableX : Expr := .var "x"

open OSR.Algebra
abbrev variableZ : Expr := .var "z"
abbrev variableA : Expr := .var "a"
abbrev variableB : Expr := .var "b"
abbrev variableC : Expr := .var "c"
abbrev variableP : Expr := .var "p"
abbrev variableQ : Expr := .var "q"
abbrev zero : Expr := .int 0
abbrev one : Expr := .int 1
abbrev sumExpression (e f : Expr) : Expr := .app2 .add e f
abbrev differenceExpression (e f : Expr) : Expr := .app2 .sub e f
abbrev productExpression (e f : Expr) : Expr := .app2 .mul e f
abbrev logarithmExpression (e : Expr) : Expr := .app1 .ln e
abbrev exponentialExpression (e : Expr) : Expr := .app1 .exp e
abbrev pow (e f : Expr) : Expr := .pow e f
abbrev rootExpression (e f : Expr) : Expr := .app2 .root e f
abbrev squareRootExpression (e : Expr) : Expr := rootExpression e (.int 2)

def algebraRulesRepository : String := "OpenSymbolicRules/Algebra"
def algebraRulesRevision : String := "e8152ba57aa7a10a270a1e9ed16f75bede335ad1"

def provenanceFromAlgebraRulesAndRubi (legacy : String) (orig : List Source := []) : Provenance :=
  { method := .derived,
    sources := { name := algebraRulesRepository, locator := legacy, revision := some algebraRulesRevision, license := some "MIT" } :: orig }

/-- Every profile of the rule set.  `default` simplifies and expands
products over sums; `factor_polynomials` factors common terms instead.  The
two orientations are kept apart, as in v0.1, so that both terminate. -/
def profiles : List String := ["default", "factor_polynomials"]

/-! ## Powers -/

/-- `(x^p)^q ⟶ x^(p q)` for integers `variableP`, `variableQ`. -/
def powPow : Rule where
  id := "algebra.power.pow_pow"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:1"
  vars := ["x", "p", "q"]
  lhs := pow (pow variableX variableP) variableQ
  rhs := pow variableX (productExpression variableP variableQ)
  conditions := [.int variableP, .int variableQ]
  profiles := ["default"]
  priority := 10
  description := "Power of a power: (x^p)^q = x^(p*q) for integer powers"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:1"

/-- `variableX^p x^q ⟶ x^(p + q)` for integers `variableP`, `variableQ`. -/
def powMulPow : Rule where
  id := "algebra.power.mul_pow"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:2"
  vars := ["x", "p", "q"]
  lhs := productExpression (pow variableX variableP) (pow variableX variableQ)
  rhs := pow variableX (sumExpression variableP variableQ)
  conditions := [.int variableP, .int variableQ]
  profiles := ["default"]
  priority := 20
  description := "Product of integer powers: x^p * x^q = x^(p+q)"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:2"

/-- `variableX^1 ⟶ x`. -/
def powOne : Rule where
  id := "algebra.power.one"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:3"
  vars := ["x"]
  lhs := pow variableX one
  rhs := variableX
  profiles := ["default"]
  priority := 30
  description := "Identity power: x^1 = x"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:3"

/-- `variableX^0 ⟶ 1` for `variableX ≠ 0`. -/
def powZero : Rule where
  id := "algebra.power.zero"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:4"
  vars := ["x"]
  lhs := pow variableX zero
  rhs := one
  conditions := [.ne variableX zero]
  profiles := ["default"]
  priority := 40
  description := "Zero power: x^0 = 1 for x != 0"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:4"

/-- `variableX^(-1) ⟶ 1/x` for `variableX ≠ 0`. -/
def powNegOne : Rule where
  id := "algebra.power.neg_one"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:5"
  vars := ["x"]
  lhs := pow variableX (.int (-1))
  rhs := .app2 .div one variableX
  conditions := [.ne variableX zero]
  profiles := ["default"]
  priority := 50
  description := "Inverse power: x^(-1) = 1/x for x != 0"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:5"

/-- `1^x ⟶ 1`. -/
def onePow : Rule where
  id := "algebra.power.one_pow"
  legacyId := some "algebra:1-powers/1.1-basic-exponents:6"
  vars := ["x"]
  lhs := pow one variableX
  rhs := one
  profiles := ["default"]
  priority := 60
  description := "Unit base: 1^x = 1"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:1-powers/1.1-basic-exponents:6"

/-! ## Logarithms -/

/-- `logarithmExpression(a b) ⟶ ln a + ln b` for `variableA > 0` and `variableB > 0` (real). -/
def lnMul : Rule where
  id := "algebra.log.ln_mul"
  legacyId := some "algebra:2-logarithms/2.1-basic-logarithms:1"
  vars := ["a", "b"]
  lhs := logarithmExpression (productExpression variableA variableB)
  rhs := sumExpression (logarithmExpression variableA) (logarithmExpression variableB)
  conditions := [.gt variableA zero, .gt variableB zero]
  profiles := ["default"]
  priority := 70
  description := "Log of a product: log(a * b) = log(a) + log(b)"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:2-logarithms/2.1-basic-logarithms:1"

/-- `logarithmExpression(a^b) ⟶ b ln a` for `variableA > 0` (real). -/
def lnPow : Rule where
  id := "algebra.log.ln_pow"
  legacyId := some "algebra:2-logarithms/2.1-basic-logarithms:2"
  vars := ["a", "b"]
  lhs := logarithmExpression (pow variableA variableB)
  rhs := productExpression variableB (logarithmExpression variableA)
  conditions := [.gt variableA zero]
  profiles := ["default"]
  priority := 80
  description := "Log of a power: log(a^b) = b * log(a)"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:2-logarithms/2.1-basic-logarithms:2"

/-- `exponentialExpression(ln z) ⟶ z` for `variableZ ≠ 0`. -/
def expLn : Rule where
  id := "algebra.log.exp_ln"
  legacyId := some "algebra:2-logarithms/2.1-basic-logarithms:3"
  vars := ["z"]
  lhs := exponentialExpression (logarithmExpression variableZ)
  rhs := variableZ
  conditions := [.ne variableZ zero]
  profiles := ["default"]
  priority := 90
  description := "Exponential and principal natural logarithm are inverse for nonzero arguments"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:2-logarithms/2.1-basic-logarithms:3"
    [{ name := "Fungrim MathJSON", locator := "corpus/log.json#d87f6e", license := some "MIT" }]

/-! ## Roots -/

/-- `squareRootExpression(a^2) ⟶ a` for `variableA ≥ 0` (real principal square root). -/
def sqrtSq : Rule where
  id := "algebra.root.sqrt_sq_nonneg"
  vars := ["a"]
  lhs := rootExpression (pow variableA (.int 2)) (.int 2)
  rhs := variableA
  conditions := [.ge variableA zero]
  profiles := ["default"]
  priority := 95
  description := "Square root of a square: sqrt(a^2) = a for a >= 0"
  provenance := { method := .authored, sources := [
    { name := "Mathlib", locator := "Real.sqrt_sq",
      revision := some "56a005855ea17e0b0958f73ec801ae140b0a1679", license := some "Apache-2.0" }] }

/-- `squareRootExpression(a^2) ⟶ |a|` (real principal square root). -/
def sqrtSqAbs : Rule where
  id := "algebra.root.sqrt_sq_abs"
  vars := ["a"]
  lhs := squareRootExpression (pow variableA (.int 2))
  rhs := .app1 .abs variableA
  profiles := ["default"]
  priority := 96
  description := "Square root of a square: sqrt(a^2) = |a|"
  provenance := { method := .authored, sources := [
    { name := "Mathlib", locator := "Real.sqrt_sq_eq_abs",
      revision := some "56a005855ea17e0b0958f73ec801ae140b0a1679", license := some "Apache-2.0" }] }

/-- `(sqrt a)^2 ⟶ a` for `variableA ≥ 0`. -/
def sqSqrt : Rule where
  id := "algebra.root.sq_sqrt"
  vars := ["a"]
  lhs := pow (squareRootExpression variableA) (.int 2)
  rhs := variableA
  conditions := [.ge variableA zero]
  profiles := ["default"]
  priority := 97
  description := "Square of a square root: sqrt(a)^2 = a for a >= 0"
  provenance := { method := .authored, sources := [
    { name := "Mathlib", locator := "Real.sq_sqrt",
      revision := some "56a005855ea17e0b0958f73ec801ae140b0a1679", license := some "Apache-2.0" }] }

/-- `squareRootExpression(a b) ⟶ sqrt a sqrt b` for `variableA ≥ 0` and `variableB ≥ 0`. -/
def sqrtMul : Rule where
  id := "algebra.root.sqrt_mul"
  vars := ["a", "b"]
  lhs := squareRootExpression (productExpression variableA variableB)
  rhs := productExpression (squareRootExpression variableA) (squareRootExpression variableB)
  conditions := [.ge variableA zero, .ge variableB zero]
  profiles := ["default"]
  priority := 98
  description := "Square root of a product: sqrt(a * b) = sqrt(a) * sqrt(b) for a, b >= 0"
  provenance := { method := .authored, sources := [
    { name := "Mathlib", locator := "Real.sqrt_mul",
      revision := some "56a005855ea17e0b0958f73ec801ae140b0a1679", license := some "Apache-2.0" }] }

/-! ## Polynomials -/

/-- `variableA (b + c) ⟶ a b + a c`. -/
def distribute : Rule where
  id := "algebra.polynomial.distribute"
  legacyId := some "algebra:3-polynomials/3.1-distribution:1"
  vars := ["a", "b", "c"]
  lhs := productExpression variableA (sumExpression variableB variableC)
  rhs := sumExpression (productExpression variableA variableB) (productExpression variableA variableC)
  profiles := ["default"]
  priority := 100
  description := "Distributive law: a * (b + c) = a * b + a * c"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:3-polynomials/3.1-distribution:1"

/-- `variableA b + a c ⟶ a (b + c)`. -/
def factorLeftAdd : Rule where
  id := "algebra.polynomial.factor_left_add"
  legacyId := some "algebra:3-polynomials/3.2-common-factor:1"
  vars := ["a", "b", "c"]
  lhs := sumExpression (productExpression variableA variableB) (productExpression variableA variableC)
  rhs := productExpression variableA (sumExpression variableB variableC)
  profiles := ["factor_polynomials"]
  priority := 110
  description := "Factor a common left factor from a sum"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:3-polynomials/3.2-common-factor:1"

/-- `variableB a + c a ⟶ (b + c) a`. -/
def factorRightAdd : Rule where
  id := "algebra.polynomial.factor_right_add"
  legacyId := some "algebra:3-polynomials/3.2-common-factor:2"
  vars := ["a", "b", "c"]
  lhs := sumExpression (productExpression variableB variableA) (productExpression variableC variableA)
  rhs := productExpression (sumExpression variableB variableC) variableA
  profiles := ["factor_polynomials"]
  priority := 120
  description := "Factor a common right factor from a sum"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:3-polynomials/3.2-common-factor:2"

/-- `variableA b - a c ⟶ a (b - c)`. -/
def factorLeftSub : Rule where
  id := "algebra.polynomial.factor_left_sub"
  legacyId := some "algebra:3-polynomials/3.2-common-factor:3"
  vars := ["a", "b", "c"]
  lhs := differenceExpression (productExpression variableA variableB) (productExpression variableA variableC)
  rhs := productExpression variableA (differenceExpression variableB variableC)
  profiles := ["factor_polynomials"]
  priority := 130
  description := "Factor a common left factor from a difference"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:3-polynomials/3.2-common-factor:3"

/-- `variableB a - c a ⟶ (b - c) a`. -/
def factorRightSub : Rule where
  id := "algebra.polynomial.factor_right_sub"
  legacyId := some "algebra:3-polynomials/3.2-common-factor:4"
  vars := ["a", "b", "c"]
  lhs := differenceExpression (productExpression variableB variableA) (productExpression variableC variableA)
  rhs := productExpression (differenceExpression variableB variableC) variableA
  profiles := ["factor_polynomials"]
  priority := 140
  description := "Factor a common right factor from a difference"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:3-polynomials/3.2-common-factor:4"

/-! ## Identities -/

/-- `variableX + 0 ⟶ x`. -/
def addZero : Rule where
  id := "algebra.identity.add_zero"
  legacyId := some "algebra:4-simplification/4.1-identities:1"
  vars := ["x"]
  lhs := sumExpression variableX zero
  rhs := variableX
  profiles := profiles
  priority := 150
  description := "Additive identity (right): x + 0 = x"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:1"

/-- `0 + x ⟶ x`. -/
def zeroAdd : Rule where
  id := "algebra.identity.zero_add"
  legacyId := some "algebra:4-simplification/4.1-identities:2"
  vars := ["x"]
  lhs := sumExpression zero variableX
  rhs := variableX
  profiles := profiles
  priority := 160
  description := "Additive identity (left): 0 + x = x"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:2"

/-- `variableX * 1 ⟶ x`. -/
def mulOne : Rule where
  id := "algebra.identity.mul_one"
  legacyId := some "algebra:4-simplification/4.1-identities:3"
  vars := ["x"]
  lhs := productExpression variableX one
  rhs := variableX
  profiles := profiles
  priority := 170
  description := "Multiplicative identity (right): x * 1 = x"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:3"

/-- `1 * x ⟶ x`. -/
def oneMul : Rule where
  id := "algebra.identity.one_mul"
  legacyId := some "algebra:4-simplification/4.1-identities:4"
  vars := ["x"]
  lhs := productExpression one variableX
  rhs := variableX
  profiles := profiles
  priority := 180
  description := "Multiplicative identity (left): 1 * x = x"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:4"

/-- `variableX * 0 ⟶ 0`. -/
def mulZero : Rule where
  id := "algebra.identity.mul_zero"
  legacyId := some "algebra:4-simplification/4.1-identities:5"
  vars := ["x"]
  lhs := productExpression variableX zero
  rhs := zero
  profiles := profiles
  priority := 190
  description := "Multiplication by zero (right): x * 0 = 0"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:5"

/-- `0 * x ⟶ 0`. -/
def zeroMul : Rule where
  id := "algebra.identity.zero_mul"
  legacyId := some "algebra:4-simplification/4.1-identities:6"
  vars := ["x"]
  lhs := productExpression zero variableX
  rhs := zero
  profiles := profiles
  priority := 200
  description := "Multiplication by zero (left): 0 * x = 0"
  provenance := provenanceFromAlgebraRulesAndRubi "algebra:4-simplification/4.1-identities:6"

/-! ## Rules not migrated -/

/-- v0.1 rules outside the fragment, with the reason: none since integer
exponents are represented. -/
def unmigratedRules : List (String × String) := []

/-! ## Proofs -/

/-- Unfold `Rule.Holds`, keeping the conditions as `hc` and the definedness of
the pattern as `hd`. -/
local macro "alg_intro" r:ident i:ident : tactic => do
  let hc := Lean.mkIdent `hc
  let hd := Lean.mkIdent `hd
  `(tactic|
    (simp only [Rule.Holds, Rule.Sound]
     intro env $hc:ident $hd:ident
     simp only [$r:ident, $i:ident, Defined, eval, Condition.Holds, intValue?_intCast, List.mem_cons,
       List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq] at $hc:ident $hd:ident ⊢
     simp only [Int.cast_ofNat, Int.cast_one, Int.cast_zero, Int.cast_neg, zpow_one, zpow_zero,
       zpow_neg_one, Option.some.injEq, exists_eq_left', Int.reduceLT, false_implies,
       true_implies, implies_true, true_and, and_true] at $hc:ident $hd:ident ⊢))

section Generic

variable {α : Type} [Field α]

theorem powPow_sound (I : FieldInterpretation α) : powPow.Sound I := by
  intro env hc hd
  simp only [powPow, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, true_and] at hc hd ⊢
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hc
  have hpq : I.toInt? (env "p" * env "q") = some (m * n) := by
    rw [(I.toInt?_eq _ _).1 hm, (I.toInt?_eq _ _).1 hn, ← Int.cast_mul]
    exact I.toInt?_cast _
  simp only [hm, hn, hpq, Option.some.injEq, exists_eq_left'] at hd ⊢
  obtain ⟨h1, h2⟩ := hd
  refine ⟨fun hmn hx => ?_, (zpow_mul _ _ _).symm⟩
  rcases lt_or_ge m 0 with hm0 | hm0
  · exact h1 hm0 hx
  · rcases eq_or_lt_of_le hm0 with h | h
    · subst h; simp at hmn
    · have hn0 : n < 0 := by
        by_contra hn0
        exact absurd hmn (not_lt.2 (mul_nonneg h.le (not_lt.1 hn0)))
      exact h2 hn0 (by rw [hx]; exact zero_zpow m h.ne')

theorem powMulPow_sound (I : FieldInterpretation α) : powMulPow.Sound I := by
  intro env hc hd
  simp only [powMulPow, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff, or_false,
    forall_eq_or_imp, forall_eq, true_and] at hc hd ⊢
  obtain ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ := hc
  have hpq : I.toInt? (env "p" + env "q") = some (m + n) := by
    rw [(I.toInt?_eq _ _).1 hm, (I.toInt?_eq _ _).1 hn, ← Int.cast_add]
    exact I.toInt?_cast _
  simp only [hm, hn, hpq, Option.some.injEq, exists_eq_left'] at hd ⊢
  obtain ⟨h1, h2⟩ := hd
  refine ⟨fun hmn hx => ?_, ?_⟩
  · rcases lt_or_ge m 0 with hm0 | hm0
    · exact h1 hm0 hx
    · exact h2 (by omega) hx
  · have h : env "x" ≠ 0 ∨ m + n ≠ 0 ∨ m = 0 ∧ n = 0 := by
      by_cases hx : env "x" = 0
      · have : 0 ≤ m := by by_contra h; exact h1 (by omega) hx
        have : 0 ≤ n := by by_contra h; exact h2 (by omega) hx
        right; omega
      · exact Or.inl hx
    exact (zpow_add' h).symm

theorem onePow_sound (I : FieldInterpretation α) : onePow.Sound I := by
  intro env _ hd
  simp only [onePow, Defined, eval, true_and] at hd ⊢
  obtain ⟨k, hk, _⟩ := hd
  simp [hk]

end Generic

theorem powPow_real : powPow.Holds .real := powPow_sound _
theorem powPow_complex : powPow.Holds .complex := powPow_sound _
theorem powMulPow_real : powMulPow.Holds .real := powMulPow_sound _
theorem powMulPow_complex : powMulPow.Holds .complex := powMulPow_sound _
theorem onePow_real : onePow.Holds .real := onePow_sound _
theorem onePow_complex : onePow.Holds .complex := onePow_sound _

theorem powOne_real : powOne.Holds .real := by
  alg_intro powOne FieldInterpretation.real

theorem powOne_complex : powOne.Holds .complex := by
  alg_intro powOne FieldInterpretation.complex

theorem powZero_real : powZero.Holds .real := by
  alg_intro powZero FieldInterpretation.real

theorem powZero_complex : powZero.Holds .complex := by
  alg_intro powZero FieldInterpretation.complex

theorem powNegOne_real : powNegOne.Holds .real := by
  alg_intro powNegOne FieldInterpretation.real
  exact ⟨hd, by simp⟩

theorem powNegOne_complex : powNegOne.Holds .complex := by
  alg_intro powNegOne FieldInterpretation.complex
  exact ⟨hd, by simp⟩

theorem lnMul_real : lnMul.Holds .real := by
  alg_intro lnMul FieldInterpretation.real
  exact ⟨⟨hc.1, hc.2⟩, Real.log_mul hc.1.ne' hc.2.ne'⟩

theorem lnPow_real : lnPow.Holds .real := by
  simp only [Rule.Holds, Rule.Sound]
  intro env hc hd
  simp only [lnPow, FieldInterpretation.real, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq, true_and, Int.cast_zero] at hc hd ⊢
  obtain ⟨⟨k, hk, _⟩, _⟩ := hd
  have hb := (intValue?_eq_some_iff _ _).1 hk
  simp only [hk]
  exact ⟨hc, by rw [Real.log_zpow, hb]⟩

/-- Over ℝ, `logarithmExpression z` is defined only for `variableZ > 0`, which is what `Real.exp_log`
needs.  The v0.1 condition `variableZ ≠ 0` alone would not suffice: Lean's
`Real.log` is even, so `exponentialExpression (log z) = -z` for `variableZ < 0`. -/
theorem expLn_real : expLn.Holds .real := by
  alg_intro expLn FieldInterpretation.real; exact Real.exp_log hd

theorem expLn_complex : expLn.Holds .complex := by
  alg_intro expLn FieldInterpretation.complex; exact Complex.exp_log hd

/-- `Real.sqrt (a ^ 2) = a` for `0 ≤ a` (`Real.sqrt_sq`). -/
theorem sqrtSq_real : sqrtSq.Holds .real := by
  simp only [Rule.Holds, Rule.Sound]
  intro env hc hd
  simp only [sqrtSq, FieldInterpretation.real, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq, true_and, Int.cast_zero, Int.cast_ofNat] at hc hd ⊢
  have ha : 0 ≤ env "a" := by
    rcases hc with h | h
    · exact h.le
    · exact h ▸ le_refl _
  have i2 : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  simp only [i2] at hd ⊢
  exact Real.sqrt_sq ha

private theorem intValue?_two_real : intValue? (2 : ℝ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)

private theorem nonneg_of_pos_or_eq_zero {x : ℝ} (h : 0 < x ∨ x = 0) : 0 ≤ x := by
  rcases h with h | h
  · exact h.le
  · exact h ▸ le_refl _

/-- `Real.sqrt (a ^ 2) = |a|` (`Real.sqrt_sq_eq_abs`). -/
theorem sqrtSqAbs_real : sqrtSqAbs.Holds .real := by
  simp only [Rule.Holds, Rule.Sound]
  intro env _ hd
  simp only [sqrtSqAbs, FieldInterpretation.real, Defined, eval, true_and, Int.cast_ofNat, intValue?_two_real] at hd ⊢
  exact Real.sqrt_sq_eq_abs _

/-- `squareRootExpression(a^2) ⟶ |a|` fails over ℂ: at `variableA = 1 + i`, `squareRootExpression((1+i)^2) = sqrt(2i)` is defined (the
principal square root, off its cut), and its square is `2i`, while `|1+i|^2 = 2`. -/
theorem sqrtSqAbs_not_holds_complex : ¬ sqrtSqAbs.Holds .complex := by
  intro h
  simp only [Rule.Holds, Rule.Sound] at h
  have iv2C : intValue? (2 : ℂ) = some 2 := (intValue?_eq_some_iff _ _).2 (by norm_num)
  have hs : (1 + Complex.I) ^ (2 : ℤ) = 2 * Complex.I := by
    rw [zpow_ofNat]; linear_combination Complex.I_sq
  have hm : 2 * Complex.I ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    right
    norm_num
  have h1 := (h (fun _ => 1 + Complex.I) (by simp [sqrtSqAbs])
    (by
      simp only [sqrtSqAbs, FieldInterpretation.complex, Defined, eval, Int.cast_ofNat, iv2C, hs]
      simp [hm])).2
  simp only [sqrtSqAbs, FieldInterpretation.complex, eval, Int.cast_ofNat, iv2C, hs] at h1
  have h2 := congrArg (· ^ 2) h1
  simp only [ComplexFunctions.sqrt, Complex.cpow_ofNat_inv_pow, ← Complex.ofReal_pow] at h2
  have h3 := congrArg Complex.im h2
  rw [Complex.ofReal_im] at h3
  norm_num at h3

/-- `Real.sqrt a ^ 2 = a` for `0 ≤ a` (`Real.sq_sqrt`). -/
theorem sqSqrt_real : sqSqrt.Holds .real := by
  simp only [Rule.Holds, Rule.Sound]
  intro env hc hd
  simp only [sqSqrt, FieldInterpretation.real, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq, true_and, Int.cast_zero, Int.cast_ofNat, intValue?_two_real] at hc hd ⊢
  exact Real.sq_sqrt (nonneg_of_pos_or_eq_zero hc)

/-- `Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b` for `0 ≤ a` (`Real.sqrt_mul`). -/
theorem sqrtMul_real : sqrtMul.Holds .real := by
  simp only [Rule.Holds, Rule.Sound]
  intro env hc hd
  simp only [sqrtMul, FieldInterpretation.real, Condition.Holds, Defined, eval, List.mem_cons, List.mem_nil_iff,
    or_false, forall_eq_or_imp, forall_eq, true_and, Int.cast_zero, Int.cast_ofNat, intValue?_two_real]
    at hc hd ⊢
  exact ⟨⟨nonneg_of_pos_or_eq_zero hc.1, nonneg_of_pos_or_eq_zero hc.2⟩, Real.sqrt_mul (nonneg_of_pos_or_eq_zero hc.1) _⟩

theorem distribute_real : distribute.Holds .real := by
  alg_intro distribute FieldInterpretation.real; ring

theorem distribute_complex : distribute.Holds .complex := by
  alg_intro distribute FieldInterpretation.complex; ring

theorem factorLeftAdd_real : factorLeftAdd.Holds .real := by
  alg_intro factorLeftAdd FieldInterpretation.real; ring

theorem factorLeftAdd_complex : factorLeftAdd.Holds .complex := by
  alg_intro factorLeftAdd FieldInterpretation.complex; ring

theorem factorRightAdd_real : factorRightAdd.Holds .real := by
  alg_intro factorRightAdd FieldInterpretation.real; ring

theorem factorRightAdd_complex : factorRightAdd.Holds .complex := by
  alg_intro factorRightAdd FieldInterpretation.complex; ring

theorem factorLeftSub_real : factorLeftSub.Holds .real := by
  alg_intro factorLeftSub FieldInterpretation.real; ring

theorem factorLeftSub_complex : factorLeftSub.Holds .complex := by
  alg_intro factorLeftSub FieldInterpretation.complex; ring

theorem factorRightSub_real : factorRightSub.Holds .real := by
  alg_intro factorRightSub FieldInterpretation.real; ring

theorem factorRightSub_complex : factorRightSub.Holds .complex := by
  alg_intro factorRightSub FieldInterpretation.complex; ring

theorem addZero_real : addZero.Holds .real := by
  alg_intro addZero FieldInterpretation.real; ring

theorem addZero_complex : addZero.Holds .complex := by
  alg_intro addZero FieldInterpretation.complex; ring

theorem zeroAdd_real : zeroAdd.Holds .real := by
  alg_intro zeroAdd FieldInterpretation.real; ring

theorem zeroAdd_complex : zeroAdd.Holds .complex := by
  alg_intro zeroAdd FieldInterpretation.complex; ring

theorem mulOne_real : mulOne.Holds .real := by
  alg_intro mulOne FieldInterpretation.real; ring

theorem mulOne_complex : mulOne.Holds .complex := by
  alg_intro mulOne FieldInterpretation.complex; ring

theorem oneMul_real : oneMul.Holds .real := by
  alg_intro oneMul FieldInterpretation.real; ring

theorem oneMul_complex : oneMul.Holds .complex := by
  alg_intro oneMul FieldInterpretation.complex; ring

theorem mulZero_real : mulZero.Holds .real := by
  alg_intro mulZero FieldInterpretation.real; ring

theorem mulZero_complex : mulZero.Holds .complex := by
  alg_intro mulZero FieldInterpretation.complex; ring

theorem zeroMul_real : zeroMul.Holds .real := by
  alg_intro zeroMul FieldInterpretation.real; ring

theorem zeroMul_complex : zeroMul.Holds .complex := by
  alg_intro zeroMul FieldInterpretation.complex; ring

/-! ## Catalogue -/

def mulZeroDiscardsOperandFinding : String :=
  "semantics: x * 0 = 0 and 0 * x = 0 discard x; under defined_pattern the pattern is required to be defined, so x is defined, and the rewrite can only enlarge the domain of definition, never change a value."

/-- The Algebra catalogue, in v0.1 load order (= priority order). -/
def catalog : List CatalogEntry := [
  { rule := powPow, ruleDecl := ``powPow,
    proofs := [(.real, ``powPow_real), (.complex, ``powPow_complex)],
    findings := ["semantics: the conditions p, q ∈ ℤ repeat what the definedness of the pattern already requires (integer exponents); they are kept."] },
  { rule := powMulPow, ruleDecl := ``powMulPow,
    proofs := [(.real, ``powMulPow_real), (.complex, ``powMulPow_complex)],
    findings := ["semantics: the conditions p, q ∈ ℤ repeat what the definedness of the pattern already requires (integer exponents); they are kept."] },
  { rule := powOne, ruleDecl := ``powOne,
    proofs := [(.real, ``powOne_real), (.complex, ``powOne_complex)] },
  { rule := powZero, ruleDecl := ``powZero,
    proofs := [(.real, ``powZero_real), (.complex, ``powZero_complex)],
    findings := ["semantics: x^0 = 1 holds in Lean for every x, including 0; the v0.1 condition x != 0 is kept, so the rule is not strengthened."] },
  { rule := powNegOne, ruleDecl := ``powNegOne,
    proofs := [(.real, ``powNegOne_real), (.complex, ``powNegOne_complex)],
    findings := ["semantics: x^(-1) is defined only for x != 0, so the v0.1 condition repeats the definedness of the pattern; it is kept."] },
  { rule := onePow, ruleDecl := ``onePow,
    proofs := [(.real, ``onePow_real), (.complex, ``onePow_complex)],
    findings := ["semantics: the fragment interprets arith1#power for integer exponents only, so the rule is certified where the exponent is an integer; the v0.1 rule states no condition on the exponent."] },
  { rule := lnMul, ruleDecl := ``lnMul,
    proofs := [(.real, ``lnMul_real)],
    findings := ["complex: not proved; relation1#gt is interpreted over ℂ between real values only; no complex proof is given yet."] },
  { rule := lnPow, ruleDecl := ``lnPow,
    proofs := [(.real, ``lnPow_real)],
    findings := ["semantics: the fragment interprets arith1#power for integer exponents only, so the rule is certified where the exponent is an integer; the v0.1 rule states no condition on the exponent.",
      "complex: not proved; relation1#gt is interpreted over ℂ between real values only; no complex proof is given yet."] },
  { rule := expLn, ruleDecl := ``expLn,
    proofs := [(.real, ``expLn_real), (.complex, ``expLn_complex)],
    findings := ["real: the v0.1 condition z != 0 (from the complex Fungrim entry d87f6e) does not suffice over ℝ; the rule holds because ln is defined only for z > 0 there, so engines must not apply it to a negative real z."] },
  { rule := sqrtSq, ruleDecl := ``sqrtSq,
    proofs := [(.real, ``sqrtSq_real)],
    findings := ["authored: not in OSR v0.1 Algebra; added for the real principal square root (Mathlib Real.sqrt_sq). Without the condition the rule is false: sqrt((-1)^2) = 1.",
      "complex: not proved; relation1#geq is interpreted over ℂ between real values only; no complex proof is given yet."] },
  { rule := sqrtSqAbs, ruleDecl := ``sqrtSqAbs,
    proofs := [(.real, ``sqrtSqAbs_real)],
    findings := ["authored: not in OSR v0.1 Algebra; the real principal square root of a square is the absolute value (Mathlib Real.sqrt_sq_eq_abs). The rule is unconditional, so the reference engine applies it.",
      "complex: false. With the principal complex square root and the modulus the rule fails over ℂ (Lean theorem OSR.Algebra.sqrtSqAbs_not_holds_complex: the square of sqrt((1+i)^2) is 2i, that of |1+i| is 2), so the reference engine is proved sound over ℂ without it (OSR.Algebra.complexProfileRules)."] },
  { rule := sqSqrt, ruleDecl := ``sqSqrt,
    proofs := [(.real, ``sqSqrt_real)],
    findings := ["authored: not in OSR v0.1 Algebra (Mathlib Real.sq_sqrt). The condition repeats the definedness of sqrt a over ℝ; it is kept so that engines see the guard.",
      "complex: not proved; relation1#geq is interpreted over ℂ between real values only; no complex proof is given yet."] },
  { rule := sqrtMul, ruleDecl := ``sqrtMul,
    proofs := [(.real, ``sqrtMul_real)],
    findings := ["authored: not in OSR v0.1 Algebra (Mathlib Real.sqrt_mul). Without the conditions the rule is false over ℝ: sqrt((-1)(-1)) = 1 while sqrt(-1) is undefined.",
      "complex: not proved; relation1#geq is interpreted over ℂ between real values only; no complex proof is given yet."] },
  { rule := distribute, ruleDecl := ``distribute,
    proofs := [(.real, ``distribute_real), (.complex, ``distribute_complex)] },
  { rule := factorLeftAdd, ruleDecl := ``factorLeftAdd,
    proofs := [(.real, ``factorLeftAdd_real), (.complex, ``factorLeftAdd_complex)] },
  { rule := factorRightAdd, ruleDecl := ``factorRightAdd,
    proofs := [(.real, ``factorRightAdd_real), (.complex, ``factorRightAdd_complex)] },
  { rule := factorLeftSub, ruleDecl := ``factorLeftSub,
    proofs := [(.real, ``factorLeftSub_real), (.complex, ``factorLeftSub_complex)] },
  { rule := factorRightSub, ruleDecl := ``factorRightSub,
    proofs := [(.real, ``factorRightSub_real), (.complex, ``factorRightSub_complex)] },
  { rule := addZero, ruleDecl := ``addZero,
    proofs := [(.real, ``addZero_real), (.complex, ``addZero_complex)] },
  { rule := zeroAdd, ruleDecl := ``zeroAdd,
    proofs := [(.real, ``zeroAdd_real), (.complex, ``zeroAdd_complex)] },
  { rule := mulOne, ruleDecl := ``mulOne,
    proofs := [(.real, ``mulOne_real), (.complex, ``mulOne_complex)] },
  { rule := oneMul, ruleDecl := ``oneMul,
    proofs := [(.real, ``oneMul_real), (.complex, ``oneMul_complex)] },
  { rule := mulZero, ruleDecl := ``mulZero,
    proofs := [(.real, ``mulZero_real), (.complex, ``mulZero_complex)],
    findings := [mulZeroDiscardsOperandFinding] },
  { rule := zeroMul, ruleDecl := ``zeroMul,
    proofs := [(.real, ``zeroMul_real), (.complex, ``zeroMul_complex)],
    findings := [mulZeroDiscardsOperandFinding] }
]

/-! ## Profiles, engine soundness and termination -/

/-- The rules of a profile, in priority order. -/
def profileRules (p : String) : List Rule :=
  (catalog.map (·.rule)).filter (p ∈ ·.profiles)

/-- The rules of a profile the engine is proved sound with over ℂ: all but
`squareRootExpression(a^2) ⟶ |a|`, which holds over ℝ only (`sqrtSqAbs_not_holds_complex`). -/
def complexProfileRules (p : String) : List Rule :=
  (profileRules p).filter (·.id != sqrtSqAbs.id)

theorem profileRules_default :
    profileRules "default" = [powPow, powMulPow, powOne, powZero, powNegOne, onePow, lnMul,
      lnPow, expLn, sqrtSq, sqrtSqAbs, sqSqrt, sqrtMul, distribute, addZero, zeroAdd, mulOne,
      oneMul, mulZero, zeroMul] :=
  rfl

theorem profileRules_factor :
    profileRules "factor_polynomials" = [factorLeftAdd, factorRightAdd, factorLeftSub,
      factorRightSub, addZero, zeroAdd, mulOne, oneMul, mulZero, zeroMul] :=
  rfl

/-- Weight of the `default` profile: logarithms weigh exponentially, so
splitting a product pays for the extra sum; products weigh multiplicatively,
so distributing pays for the extra product. -/
def defaultWeight : Weight where
  int _ := 1
  const _ := 1
  op1 o variableA := match o with
    | .ln => 4 ^ (variableA + 1)
    | _ => variableA + 1
  op2 o variableA variableB := match o with
    | .mul => (variableA + 2) * (variableB + 2)
    | _ => variableA + variableB + 5
  pow variableA variableB := variableA + variableB + 2
  mono1 o variableA a' h := by
    cases o <;> simp only
    all_goals first | omega | exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  mono2l o variableA a' variableB h := by cases o <;> simp only <;> first | omega | nlinarith
  mono2r o variableA variableB b' h := by cases o <;> simp only <;> first | omega | nlinarith
  monoPowl _ _ _ h := by omega
  monoPowr _ _ _ h := by omega

/-- Weight of the `factor_polynomials` profile: every operator adds one, so
factoring removes one occurrence of the common factor. -/
def factorWeight : Weight where
  int _ := 1
  const _ := 1
  op1 _ variableA := variableA + 1
  op2 _ variableA variableB := variableA + variableB + 1
  pow variableA variableB := variableA + variableB + 1
  mono1 _ _ _ h := by omega
  mono2l _ _ _ _ h := by omega
  mono2r _ _ _ _ h := by omega
  monoPowl _ _ _ h := by omega
  monoPowr _ _ _ h := by omega

/-- Only the unconditional rules of a profile must decrease: the engine never
applies the others. -/
theorem rulesDecrease_defaultWeight : defaultWeight.RulesDecrease (profileRules "default") := by
  rw [profileRules_default]
  simp only [Weight.RulesDecrease, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro hc env <;>
    simp only [Weight.eval, defaultWeight, powPow, powMulPow, powOne, powZero, powNegOne, onePow,
      lnMul, lnPow, expLn, sqrtSq, sqrtSqAbs, sqSqrt, sqrtMul, distribute, addZero, zeroAdd, mulOne, oneMul, mulZero, zeroMul,
      List.isEmpty_cons, Bool.false_eq_true] at hc ⊢
  all_goals first | omega | nlinarith

theorem rulesDecrease_factorWeight :
    factorWeight.RulesDecrease (profileRules "factor_polynomials") := by
  rw [profileRules_factor]
  simp only [Weight.RulesDecrease, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro _ env <;>
    simp only [Weight.eval, factorWeight, factorLeftAdd, factorRightAdd, factorLeftSub,
      factorRightSub, addZero, zeroAdd, mulOne, oneMul, mulZero, zeroMul] <;> omega

theorem default_terminates : Terminates (profileRules "default") defaultWeight :=
  defaultWeight.terminates _ rulesDecrease_defaultWeight

theorem factor_terminates : Terminates (profileRules "factor_polynomials") factorWeight :=
  factorWeight.terminates _ rulesDecrease_factorWeight

private theorem catalog_rhsClosed : ∀ e ∈ catalog, e.rule.rhsClosed = true := by
  intro e he
  simp only [catalog, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem holds_of_mem_catalog_of_conditions_isEmpty (d : Domain) (hd : d ≠ .boolean) :
    ∀ e ∈ catalog, e.rule.conditions.isEmpty → (d = .real ∨ e.rule.id ≠ sqrtSqAbs.id) →
      e.rule.Holds d := by
  intro e he hc hr
  simp only [catalog, List.mem_cons, List.mem_nil_iff, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [powPow, powMulPow, powZero, powNegOne, lnMul, lnPow, expLn, sqrtSq, sqSqrt, sqrtMul]
      at hc <;> cases d
  all_goals first
    | exact absurd rfl hd
    | exact powOne_real | exact powOne_complex | exact onePow_real | exact onePow_complex
    | exact sqrtSqAbs_real
    | exact distribute_real
    | exact distribute_complex | exact factorLeftAdd_real | exact factorLeftAdd_complex
    | exact factorRightAdd_real | exact factorRightAdd_complex | exact factorLeftSub_real
    | exact factorLeftSub_complex | exact factorRightSub_real | exact factorRightSub_complex
    | exact addZero_real | exact addZero_complex | exact zeroAdd_real | exact zeroAdd_complex
    | exact mulOne_real | exact mulOne_complex | exact oneMul_real | exact oneMul_complex
    | exact mulZero_real | exact mulZero_complex | exact zeroMul_real | exact zeroMul_complex
    | (exfalso; simp [sqrtSqAbs] at hr; done)

theorem profileRules_sound_real (p : String) : RulesSound FieldInterpretation.real (profileRules p) := by
  intro r hr hc
  simp only [profileRules, List.mem_filter, List.mem_map] at hr
  obtain ⟨⟨e, he, rfl⟩, _⟩ := hr
  exact ⟨holds_of_mem_catalog_of_conditions_isEmpty .real (by decide) e he hc (Or.inl rfl), catalog_rhsClosed e he⟩

theorem complexProfileRules_sound (p : String) :
    RulesSound FieldInterpretation.complex (complexProfileRules p) := by
  intro r hr hc
  simp only [complexProfileRules, profileRules, List.mem_filter, List.mem_map] at hr
  obtain ⟨⟨⟨e, he, rfl⟩, _⟩, hid⟩ := hr
  exact ⟨holds_of_mem_catalog_of_conditions_isEmpty .complex (by decide) e he hc (Or.inr (by simpa using hid)),
    catalog_rhsClosed e he⟩

/-- Running the reference engine with any Algebra profile over ℝ preserves
definedness and value. -/
theorem normalize_sound_real (p : String) (fuel : Nat) (env : String → ℝ) (e : Expr) :
    Preserves FieldInterpretation.real env e (normalize (profileRules p) fuel e).result :=
  normalize_sound _ (profileRules_sound_real p) fuel e

/-- Running the reference engine with any Algebra profile over ℂ, without the real-only
`squareRootExpression(a^2) ⟶ |a|`, preserves definedness and value. -/
theorem normalize_complexProfileRules_sound (p : String) (fuel : Nat) (env : String → ℂ) (e : Expr) :
    Preserves FieldInterpretation.complex env e (normalize (complexProfileRules p) fuel e).result :=
  normalize_sound _ (complexProfileRules_sound p) fuel e

end OSR.Algebra

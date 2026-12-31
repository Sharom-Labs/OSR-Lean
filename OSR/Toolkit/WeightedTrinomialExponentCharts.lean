module

public import OSR.Toolkit.LinearCombination

@[expose] public section

/-! # Two endpoint charts for a weighted sum of powers

For `S = a x^q + b x^n + c x^r`, differentiate
`x * x^m * S^(p+1) / x^j`. The term of `S` at order `j`
then contributes a constant multiple of `x^m S^p`. The other
terms form the residual; the power of `S` is never distributed.
The two endpoint coefficients cannot vanish together when
`a c p (r - q) ≠ 0`.
-/

namespace OSR.Toolkit.WeightedTrinomialExponentCharts

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

abbrev v := Expr.var
abbrev z := Expr.int
abbrev mul := Expr.app2 .mul
abbrev add := Expr.app2 .add
abbrev neg (u : Expr) := mul (z (-1)) u
abbrev inv (u : Expr) := Expr.pow u (z (-1))
abbrev x := v "x"
abbrev a := v "a"
abbrev b := v "b"
abbrev c := v "c"
abbrev m := v "m"
abbrev p := v "p"
abbrev q := v "q"
abbrev n := v "n"
abbrev r := v "r"
abbrev monomial (order : Expr) := Expr.pow x order
abbrev first := mul a (monomial q)
abbrev middle := mul b (monomial n)
abbrev last := mul c (monomial r)

def base : Expr := add (add first middle) last

def body : Expr := mul (monomial m) (.pow base p)

def endpoint (low : Bool) : Expr := if low then q else r

def scalar (low : Bool) : Expr :=
  mul (if low then a else c) (add (add m (z 1)) (mul p (endpoint low)))

def leftover (low : Bool) : Expr :=
  let weight := fun order => add (add (add m (z 1)) (neg (endpoint low))) (mul (add p (z 1)) order)
  if low then add (mul (weight n) middle) (mul (weight r) last)
  else add (mul (weight q) first) (mul (weight n) middle)

def result (low : Bool) : Expr :=
  mul (inv (scalar low))
    (add (mul (mul (mul x (monomial m)) (inv (monomial (endpoint low)))) (.pow base (add p (z 1))))
      (neg (v "I1")))

def integrals (low : Bool) : List (String × Expr) :=
  [("I1", mul (mul (mul (monomial m) (inv (monomial (endpoint low)))) (.pow base p)) (leftover low))]

def conditions (low : Bool) : List Condition := [.ne (scalar low) (z 0)]

theorem endpoint_divisors {K : Type} [Field K] {a c m p q r : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (hp : p ≠ 0) (hqr : q ≠ r) :
    a * (m + 1 + p*q) ≠ 0 ∨ c * (m + 1 + p*r) ≠ 0 := by
  by_cases h : m+1+p*q = 0
  · right
    refine mul_ne_zero hc fun hz => hqr (mul_left_cancel₀ hp ?_)
    linear_combination h - hz
  · exact .inl (mul_ne_zero ha h)

/-- Differentiate the boundary with no composition or product law for
variable powers; the only change of order is the integer shift of `S^p`. -/
private theorem boundary_derivative {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P)
    {t a b c m p q n r j : K}
    (hm : P.powDefined t m) (hq : P.powDefined t q) (hn : P.powDefined t n)
    (hr : P.powDefined t r) (hj : P.powDefined t j)
    (hS : P.powDefined (a * P.pow t q + b * P.pow t n + c * P.pow t r) p) :
    HasDerivAt (fun x => x * P.pow x m * (P.pow x j)⁻¹ *
        P.pow (a * P.pow x q + b * P.pow x n + c * P.pow x r) (p+1))
      (P.pow t m * (P.pow t j)⁻¹ * P.pow (a * P.pow t q + b * P.pow t n + c * P.pow t r) p *
        ((m+1-j+(p+1)*q) * (a * P.pow t q) + (m+1-j+(p+1)*n) * (b * P.pow t n) +
          (m+1-j+(p+1)*r) * (c * P.pow t r))) t := by
  have ht := L.pow.ne_zero _ _ hj
  have hJ := L.pow_ne hj
  have hQ := (((L.pow.hasDerivAt_pow_div hq).const_mul a).add ((L.pow.hasDerivAt_pow_div hn).const_mul b)).add
    ((L.pow.hasDerivAt_pow_div hr).const_mul c)
  have hS' := L.pow.hasDerivAt_comp_div (p := p+1)
    (f := fun x => a * P.pow x q + b * P.pow x n + c * P.pow x r)
    (L.pow.defined_add_one hS) hQ
  have hT := (((hasDerivAt_id' t).fun_mul (L.pow.hasDerivAt_pow_div hm)).fun_mul
    ((L.pow.hasDerivAt_pow_div hj).inv hJ)).fun_mul hS'
  refine hT.congr_deriv ?_
  rw [L.pow.pow_add_one p (L.pow.ne_zero _ _ hS)]
  simp only [Pi.inv_apply]
  field_simp [ht, hJ, L.pow.ne_zero _ _ hS]
  ring

/-- Each chart needs only its nonzero scalar coefficient. The source supplies
all varying factors used in the residual, including the inverse monomial. -/
theorem holds_of_laws {K : Type} [NontriviallyNormedField K] [CharZero K]
    {I : FieldInterpretation K} {P : PowerExtension I} (L : InterpretationLaws I P) (low : Bool) :
    ReductionHoldsForAllExponents I P "x" (conditions low) body (result low) (integrals low) := by
  intro env hc t hF
  cases low <;>
    simp [conditions, body, result, integrals, scalar, leftover, endpoint, base,
      ConditionHoldsWithPowers, DefinedWithPowers, evalWithPowers, assignmentWithIntegralValues, L.pow.pow_neg_one] at hc hF ⊢
  all_goals
    obtain ⟨hm, ⟨⟨hq, hn⟩, hr⟩, hS⟩ := hF
    have hS' := hS.mono fun _ h => L.pow.defined_add_one h
    have hQ' : ∀ᶠ x in 𝓝 t, P.pow x (env "q") ≠ 0 ∨ P.powDefined (P.pow x (env "q")) (-1) :=
      hq.mono fun _ h => Or.inl (L.pow_ne h)
    have hR' : ∀ᶠ x in 𝓝 t, P.pow x (env "r") ≠ 0 ∨ P.powDefined (P.pow x (env "r")) (-1) :=
      hr.mono fun _ h => Or.inl (L.pow_ne h)
    refine ⟨by tauto, fun Φ hΦ => ⟨⟨Or.inl hc, by tauto⟩, ?_⟩⟩
  case false =>
    have hd := boundary_derivative L hm.self_of_nhds hq.self_of_nhds hn.self_of_nhds hr.self_of_nhds
      hr.self_of_nhds hS.self_of_nhds
    convert (hd.sub hΦ).const_mul (env "c" * (env "m"+1+env "p"*env "r"))⁻¹ using 1
    · funext y; simp [sub_eq_add_neg]
    · field_simp [hc.1, hc.2, L.pow_ne hr.self_of_nhds]
      ring
  case true =>
    have hd := boundary_derivative L hm.self_of_nhds hq.self_of_nhds hn.self_of_nhds hr.self_of_nhds
      hq.self_of_nhds hS.self_of_nhds
    convert (hd.sub hΦ).const_mul (env "a" * (env "m"+1+env "p"*env "q"))⁻¹ using 1
    · funext y; simp [sub_eq_add_neg]
    · field_simp [hc.1, hc.2, L.pow_ne hq.self_of_nhds]
      ring

end OSR.Toolkit.WeightedTrinomialExponentCharts

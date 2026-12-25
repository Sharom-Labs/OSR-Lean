module

public import OSR.Heads.Binomial
public import OSR.Toolkit.ExpandedFactors
public import OSR.Toolkit.LinearCombinationPolynomials
public import OSR.Toolkit.LinearCombinationSums
public import OSR.Toolkit.PolynomialSums

@[expose] public section

/-!
# Rules that multiply out a power of a sum of two terms

`∫ C (u + w)^p dx = ∫ C Σₖ binomial(p, k) u^(p - k) w^k dx` with `k` from 0 to a natural number `p`,
for any other factors `C`.

A sum reads the powers in its terms with integer exponents only.  So `u` and `w` may contain powers
with numerals as exponents, but not `x^n` with a symbolic `n` (`Expr.hasNumeralPowers`).

* `naturalExponent cs p`: the conditions `cs` say that `p` is a natural number;
* `binomial_expansion_read`: the sum is defined and has the value `(u + w)^p`;
* `IsBinomialExpansion r`: the rule `r` has the form above;
* `holdsForAllExponentsWithHeads_real_of_binomial_expansion`, `holdsForAllExponentsWithHeads_complex_of_binomial_expansion`: `r` holds.
-/

namespace OSR

/-- `Σₖ binomial(p, k) u^(p - k) w^k`, with `k` from 0 to `p`. -/
def Expr.binomialExpansion (u w p : Expr) : Expr :=
  .bind ⟨"arith1", "sum"⟩ "k"
    (.cons (.app2 .mul (.app2 .mul
      (.head ⟨"combinat1", "binomial"⟩ (.cons p (.cons (.var "k") .nil)))
      (.pow u (.app2 .add p (.app2 .mul (.int (-1)) (.var "k"))))) (.pow w (.var "k"))) .nil)
    (.cons (.int 0) (.cons p .nil))

/-- The parts `u`, `w`, and `p` of `Expr.binomialExpansion u w (.var p)`. -/
def Expr.binomialParts : Expr → Expr × Expr × String
  | .bind _ _ (.cons (.app2 .mul (.app2 .mul (.head _ (.cons (.var p) _)) (.pow u _))
      (.pow w _)) _) _ => (u, w, p)
  | _ => (.int 0, .int 0, "k")

/-- Every power has a numeral as its exponent, and the variable `k` doesn't occur. -/
def Expr.hasNumeralPowers (k : String) : Expr → Bool
  | .var y => decide (y ≠ k)
  | .int _ => true
  | .const _ => true
  | .app1 _ a => a.hasNumeralPowers k
  | .app2 _ a b => a.hasNumeralPowers k && b.hasNumeralPowers k
  | .pow a (.int _) => a.hasNumeralPowers k
  | _ => false

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads

/-! ### Natural numbers as exponents -/

/-- The conditions say that `p` is a natural number. -/
def naturalExponent (cs : List Condition) (p : String) : Bool :=
  (cs.any fun c => decide (c = .int (.var p))) &&
    cs.any fun c => decide (c = .ge (.var p) (.int 0))

theorem mem_of_any {cs : List Condition} {c : Condition} (h : (cs.any fun d => decide (d = c)) = true) :
    c ∈ cs := by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.1 h
  exact of_decide_eq_true e ▸ hd

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

theorem exists_nat_of_natural_exponent (L : PolynomialLawsNearPoint I P) {cs : List Condition} {env : String → 𝕜}
    (hc : ∀ c ∈ cs, ConditionHoldsWithPowers I P env c) {p : String} (h : naturalExponent cs p = true) :
    ∃ N : ℕ, env p = N := by
  rw [naturalExponent, Bool.and_eq_true] at h
  obtain ⟨-, n, hn⟩ := hc _ (mem_of_any h.1)
  have hn' : env p = n := (I.toInt?_eq _ _).1 hn
  obtain ⟨-, -, h₁ | h₁⟩ := hc _ (mem_of_any h.2)
  · have h₂ : I.lt ((0 : ℤ) : 𝕜) (env p) := h₁
    rw [hn'] at h₂
    obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le (L.lt_intCast 0 n h₂).le
    exact ⟨N, by rw [hn', Int.cast_natCast]⟩
  · have h₂ : env p = ((0 : ℤ) : 𝕜) := h₁
    exact ⟨0, by rw [h₂]; simp⟩

/-- A power whose exponent is a natural number, as a sum reads it. -/
theorem pow_nat_read {ρ : String → 𝕜} {a e : Expr} (m : ℕ) [CharZero 𝕜] (he : eval I ρ e = m)
    (hd : Defined I ρ e) (ha : Defined I ρ a) :
    Defined I ρ (.pow a e) ∧ eval I ρ (.pow a e) = eval I ρ a ^ m :=
  ⟨⟨ha, hd, m, toInt_nat I m he, fun h => absurd h (by omega)⟩, by
    rw [eval_pow_of_toInt?_eq_some (toInt_nat I m he), zpow_natCast]⟩

/-! ### The sum -/

/-- An expression with numerals as exponents has the same value inside a sum over `k`. -/
theorem eval_of_has_numeral_powers (K : PowerDerivativeLaws I P) {k : String} {ρ ρ' : String → 𝕜}
    (hρ : ∀ y, y ≠ k → ρ' y = ρ y) {e : Expr} (h : e.hasNumeralPowers k = true) :
    evalWithPowers I P ρ e = eval I ρ' e ∧ (DefinedWithPowers I P ρ e → Defined I ρ' e) := by
  induction e with
  | var y => exact ⟨(hρ y (of_decide_eq_true h)).symm, fun _ => trivial⟩
  | int z => exact ⟨rfl, fun _ => trivial⟩
  | const c => cases c; exact ⟨rfl, fun _ => trivial⟩
  | app1 o a ih =>
    obtain ⟨h₁, h₂⟩ := ih h
    refine ⟨by cases o <;> simp only [evalWithPowers, eval, h₁], fun hd => ?_⟩
    cases o with
    | neg | sin | cos | exp => exact h₂ hd
    | _ =>
      have hr := hd.2
      rw [h₁] at hr
      exact ⟨h₂ hd.1, hr⟩
  | app2 o a b iha ihb =>
    have h' : (a.hasNumeralPowers k && b.hasNumeralPowers k) = true := h
    rw [Bool.and_eq_true] at h'
    obtain ⟨h₁, h₂⟩ := iha h'.1
    obtain ⟨h₃, h₄⟩ := ihb h'.2
    refine ⟨by cases o <;> simp only [evalWithPowers, eval, h₁, h₃], fun hd => ?_⟩
    cases o with
    | add | sub | mul => exact ⟨h₂ hd.1, h₄ hd.2⟩
    | div =>
      have hr := hd.2.2
      rw [h₃] at hr
      exact ⟨h₂ hd.1, h₄ hd.2.1, hr⟩
    | root =>
      have hr := hd.2.2
      rw [h₁, h₃] at hr
      exact ⟨h₂ hd.1, h₄ hd.2.1, hr⟩
  | pow a e iha _ =>
    cases e with
    | int z =>
      obtain ⟨h₁, h₂⟩ := iha h
      have hz : I.toInt? (eval I ρ' (.int z)) = some z := I.toInt?_cast z
      refine ⟨?_, fun hd => ⟨h₂ hd.1, trivial, z, hz, fun hz₀ => ?_⟩⟩
      · rw [eval_pow_of_toInt?_eq_some hz, ← h₁]
        exact K.pow_int _ z
      · rw [← h₁]
        rcases hd.2.2 with ⟨-, n, hn, h₃⟩ | h₃
        · have hn' : some z = some n := (I.toInt?_cast z).symm.trans hn
          have hn₁ := Option.some.inj hn'
          exact h₃ (by omega)
        · exact K.ne_zero _ _ h₃
    | _ => exact absurd h Bool.false_ne_true
  | _ => exact absurd h Bool.false_ne_true

/-- **The binomial theorem**, as the statements write it. -/
theorem binomial_expansion_read [CharZero 𝕜] (K : PowerDerivativeLaws I P)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) {ρ : String → 𝕜} {u w : Expr} {p : String}
    (hp : p ≠ "k") (hu : u.hasNumeralPowers "k" = true) (hw : w.hasNumeralPowers "k" = true)
    {N : ℕ} (hN : ρ p = N) (h₁ : DefinedWithPowers I P ρ u) (h₂ : DefinedWithPowers I P ρ w) :
    DefinedWithPowers I P ρ (.binomialExpansion u w (.var p)) ∧
      evalWithPowers I P ρ (.binomialExpansion u w (.var p)) = (evalWithPowers I P ρ u + evalWithPowers I P ρ w) ^ N := by
  let b : Expr := .app2 .mul (.app2 .mul
    (.head ⟨"combinat1", "binomial"⟩ (.cons (.var p) (.cons (.var "k") .nil)))
    (.pow u (.app2 .add (.var p) (.app2 .mul (.int (-1)) (.var "k"))))) (.pow w (.var "k"))
  let f : PartialFunction 𝕜 := ⟨fun v => eval I (Function.update ρ "k" v) b,
    fun v => Defined I (Function.update ρ "k" v) b⟩
  have key : ∀ i < N + 1, f.dom (i : 𝕜) ∧ f.val (i : 𝕜) =
      evalWithPowers I P ρ w ^ i * evalWithPowers I P ρ u ^ (N - i) * (N.choose i : 𝕜) := by
    intro i hi
    have hρ : ∀ y, y ≠ "k" → Function.update ρ "k" (i : 𝕜) y = ρ y :=
      fun y hy => Function.update_of_ne hy _ _
    have hpi : Function.update ρ "k" (i : 𝕜) p = N := (hρ p hp).trans hN
    have hki : Function.update ρ "k" (i : 𝕜) "k" = i := Function.update_self _ _ _
    obtain ⟨u₁, u₂⟩ := eval_of_has_numeral_powers K hρ hu
    obtain ⟨w₁, w₂⟩ := eval_of_has_numeral_powers K hρ hw
    have e₁ : eval I (Function.update ρ "k" (i : 𝕜))
        (.app2 .add (.var p) (.app2 .mul (.int (-1)) (.var "k"))) = ((N - i : ℕ) : 𝕜) := by
      simp only [eval, hpi, hki]
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    obtain ⟨u₃, u₄⟩ := pow_nat_read (I := I) (N - i) e₁ ⟨trivial, trivial, trivial⟩ (u₂ h₁)
    obtain ⟨w₃, w₄⟩ := pow_nat_read (I := I) (ρ := Function.update ρ "k" (i : 𝕜)) (e := .var "k") i
      hki trivial (w₂ h₂)
    have b₁ : I.ext.headDefined binomial.sym
        [Function.update ρ "k" (i : 𝕜) p, Function.update ρ "k" (i : 𝕜) "k"] :=
      (hB _).2.2 ⟨⟨N, hpi.symm⟩, ⟨i, hki.symm⟩⟩
    have b₂ : I.ext.head binomial.sym [(N : 𝕜), (i : 𝕜)] = (N.choose i : 𝕜) := by
      refine (hB _).1.trans ?_
      change ((natValue (N : 𝕜)).choose (natValue (i : 𝕜)) : 𝕜) = _
      rw [Heads.natValue_cast, Heads.natValue_cast]
    refine ⟨⟨⟨⟨⟨trivial, trivial, trivial⟩, b₁⟩, u₃⟩, w₃⟩, ?_⟩
    change I.ext.head binomial.sym
        [Function.update ρ "k" (i : 𝕜) p, Function.update ρ "k" (i : 𝕜) "k"] *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow u _) *
      eval I (Function.update ρ "k" (i : 𝕜)) (.pow w (.var "k")) = _
    rw [u₄, w₄, hpi, hki, b₂, ← u₁, ← w₁]
    ring
  have s := finiteSum_head_eq_sum_range hS (f := f) (b := (N : 𝕜)) (N + 1) (by push_cast; ring)
    (fun i => evalWithPowers I P ρ w ^ i * evalWithPowers I P ρ u ^ (N - i) * (N.choose i : 𝕜)) key
  have a : evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons (.var p) .nil)) = [0, (N : 𝕜)] := by
    simp [evalArgumentsWithPowers, evalWithPowers, hN]
  refine ⟨⟨⟨trivial, trivial, trivial⟩, ⟨⟨((0 : ℕ) : 𝕜), (key 0 (by omega)).1⟩, trivial⟩, ?_⟩, ?_⟩
  · change I.ext.bindDefined finiteSum.sym [f]
      (evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons (.var p) .nil)))
    rw [a]
    exact s.1
  · change I.ext.bind finiteSum.sym [f.val]
      (evalArgumentsWithPowers I P ρ (.cons (.int 0) (.cons (.var p) .nil))) = _
    rw [a, s.2, add_comm (evalWithPowers I P ρ u), add_pow]

/-! ### Rules -/

section Rules

variable {r : CalculusRule}

/-- The rule `r` is `∫ C (u + w)^p dx = ∫ C Σₖ binomial(p, k) u^(p - k) w^k dx`, with conditions
that make `p` a natural number. -/
structure IsBinomialExpansion (r : CalculusRule) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", newIntegrand r)] := by rfl
  expansion : (newIntegrand r).expandedFactor =
    .binomialExpansion (newIntegrand r).expandedFactor.binomialParts.1
      (newIntegrand r).expandedFactor.binomialParts.2.1
      (.var (newIntegrand r).expandedFactor.binomialParts.2.2) := by rfl
  factors : @List.isPerm _ instBEqOfDecidableEq r.body.factors ((newIntegrand r).cofactors.flatMap Expr.factors ++
    [.pow (.app2 .add (newIntegrand r).expandedFactor.binomialParts.1
      (newIntegrand r).expandedFactor.binomialParts.2.1)
      (.var (newIntegrand r).expandedFactor.binomialParts.2.2)]) = true := by decide
  numeralPowers : ((newIntegrand r).expandedFactor.binomialParts.1.hasNumeralPowers "k" &&
    (newIntegrand r).expandedFactor.binomialParts.2.1.hasNumeralPowers "k") = true := by decide
  exponent : (naturalExponent r.conditions (newIntegrand r).expandedFactor.binomialParts.2.2 &&
    decide ((newIntegrand r).expandedFactor.binomialParts.2.2 ≠ "k" ∧
      (newIntegrand r).expandedFactor.binomialParts.2.2 ≠ "x")) = true := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_binomial_expansion [CharZero 𝕜] (L : PolynomialLawsNearPoint I P)
    (hB : I.ext.GivesMeaning binomial.sym binomialMeaning)
    (hS : I.ext.GivesMeaning finiteSum.sym finiteSumMeaning) (hr : IsBinomialExpansion r) :
    r.HoldsAwayFromExcludedPointsWithPowers I P := by
  obtain ⟨hn, hk⟩ := (Bool.and_eq_true _ _).mp hr.exponent
  obtain ⟨hk, hx⟩ := of_decide_eq_true hk
  obtain ⟨hu, hw⟩ := (Bool.and_eq_true _ _).mp hr.numeralPowers
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1") [("I1", newIntegrand r)] := by
    refine reductionHoldsForAllExponents_expand_factor (by decide)
      (e := .pow (.app2 .add (newIntegrand r).expandedFactor.binomialParts.1
        (newIntegrand r).expandedFactor.binomialParts.2.1)
        (.var (newIntegrand r).expandedFactor.binomialParts.2.2))
      ((@List.isPerm_iff _ instBEqOfDecidableEq _ _ _).1 hr.factors) fun env hc t hd => ?_
    obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hn
    have hN' : Function.update env "x" t (newIntegrand r).expandedFactor.binomialParts.2.2 = N :=
      (Function.update_of_ne hx _ _).trans hN
    obtain ⟨h₁, h₂⟩ := binomial_expansion_read L.pow hB hS hk hu hw hN' hd.1.1 hd.1.2
    rw [← hr.expansion] at h₁ h₂
    refine ⟨h₁, h₂.trans ?_⟩
    simp only [evalWithPowers, hN']
    rw [← Int.cast_natCast, L.pow.pow_int, zpow_natCast]
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

/-- **A rule that multiplies out a power of a sum of two terms holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_binomial_expansion (hr : IsBinomialExpansion r) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_binomial_expansion (PolynomialLawsNearPoint.realWithHeads E) (hE binomial (by simp) _ rfl)
    (hE finiteSum (by simp) _ rfl) hr

/-- **A rule that multiplies out a power of a sum of two terms holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_binomial_expansion (hr : IsBinomialExpansion r) :
    r.HoldsForAllExponentsWithHeads [binomial, finiteSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, binomial, finiteSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_binomial_expansion (PolynomialLawsNearPoint.complexWithHeads E) (hE binomial (by simp) _ rfl)
    (hE finiteSum (by simp) _ rfl) hr

end Rules

end OSR.Toolkit

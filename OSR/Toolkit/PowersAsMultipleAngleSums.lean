module

public import OSR.Heads.MultipleAngleSums
public import OSR.Toolkit.AssumedExpansions
public import OSR.Toolkit.BinomialExpansion

@[expose] public section

/-!
# Rules that write powers of sines and cosines as sums of cosines of multiple angles

RUBI's `ExpandTrigReduce` writes powers of sines and cosines as sums of sines and cosines of
multiple angles.  Here the integral has one of the sums of `OSR/Heads/MultipleAngleSums.lean`, and
`sin z` is read as `cos(z - π/2)`:

* `(a + b f(z))^p` is `osr1#multiple_angle_sum[a, b, z', p]`, and `f(z)^p` is the same with `a = 0`
  and `b = 1`;
* `f(y)^m g(z)^n` is `osr1#multiple_angle_product_sum[y', m, z', n]`.

* `Expr.multipleAngles e`: the sum for `e`, and the names of its exponents;
* `multiple_angle_sum_read`, `multiple_angle_product_sum_read`: the sums have these values;
* `IsMultipleAngleRewriting r e`: the rule `r` has the sum in place of the factor `e`;
* `holdsFX_…_of_multipleAngleSum`, `holdsFX_…_of_multipleAngleProductSum`: `r` holds;
* `IsShiftedCosineProduct r F G Y Z p q`: the rule `r` is about `F^p G^q` for functions `F` and `G`
  that can be written as `cos Y` and `cos Z`;
* `holdsFX_…_of_shiftedCosineProduct`: `r` holds.
-/

namespace OSR

/-- `osr1#multiple_angle_sum[a, b, z, p]`. -/
def Expr.multipleAngleSum (a b z p : Expr) : Expr :=
  .head ⟨"osr1", "multiple_angle_sum"⟩ (.cons a (.cons b (.cons z (.cons p .nil))))

/-- `osr1#multiple_angle_product_sum[y, m, z, n]`. -/
def Expr.multipleAngleProductSum (y m z n : Expr) : Expr :=
  .head ⟨"osr1", "multiple_angle_product_sum"⟩ (.cons y (.cons m (.cons z (.cons n .nil))))

/-- `z - π/2`. -/
def Expr.minusRightAngle (z : Expr) : Expr :=
  .app2 .add z (.app2 .mul (.app2 .mul (.int (-1)) (.const .pi)) (.pow (.int 2) (.int (-1))))

/-- The angle whose cosine is `sin z` or `cos z`. -/
def Expr.cosineAngle : UnaryOperation → Expr → Option Expr
  | .sin, z => some z.minusRightAngle
  | .cos, z => some z
  | _, _ => none

/-- The sum for `f(z)^p`, `(a + b f(z))^p`, or `f(y)^m g(z)^n`, and the names of the exponents. -/
def Expr.multipleAngles : Expr → Option (Expr × List String)
  | .pow (.app1 o z) (.var p) =>
    (z.cosineAngle o).map fun w => (.multipleAngleSum (.int 0) (.int 1) w (.var p), [p])
  | .pow (.app2 .add a (.app2 .mul b (.app1 o z))) (.var p) =>
    (z.cosineAngle o).map fun w => (.multipleAngleSum a b w (.var p), [p])
  | .app2 .mul (.pow (.app1 o y) (.var m)) (.pow (.app1 o' z) (.var n)) =>
    match y.cosineAngle o, z.cosineAngle o' with
    | some v, some w => some (.multipleAngleProductSum v (.var m) w (.var n), [m, n])
    | _, _ => none
  | _ => none

/-- Whether an expression is a product. -/
def Expr.isProduct : Expr → Bool
  | .app2 .mul _ _ => true
  | _ => false

end OSR

namespace OSR.Toolkit

open OSR OSR.Calculus OSR.FractionalPower OSR.Heads Filter Topology

variable {𝕜 : Type} [NontriviallyNormedField 𝕜] [CharZero 𝕜] {I : FieldInterpretation 𝕜} {P : PowerExtension I}

/-- What the proofs need of an interpretation: its cosine, and `sin z = cos(z - π/2)`. -/
structure ReadsCosine (I : FieldInterpretation 𝕜) : Prop where
  isCosine : IsCosine I.cos
  sin_eq : ∀ z, I.sin z = I.cos (z + -1 * I.pi * 2⁻¹)

theorem reads_cosine_real (E : HeadInterpretation ℝ) : ReadsCosine (FieldInterpretation.real.withHeadInterpretation E) :=
  ⟨is_cosine_real, fun z => by
    change Real.sin z = Real.cos (z + -1 * Real.pi * 2⁻¹)
    rw [← Real.cos_sub_pi_div_two]
    congr 1
    ring⟩

theorem reads_cosine_complex (E : HeadInterpretation ℂ) : ReadsCosine (FieldInterpretation.complex.withHeadInterpretation E) :=
  ⟨is_cosine_complex, fun z => by
    change Complex.sin z = Complex.cos (z + -1 * (Real.pi : ℂ) * 2⁻¹)
    rw [← Complex.cos_sub_pi_div_two]
    congr 1
    ring⟩

/-! ### The sums -/

/-- **`osr1#multiple_angle_sum[a, b, z, p]` is `(a + b cos z)^p`** for a natural number `p`,
wherever `a`, `b`, and `z` have values. -/
theorem multiple_angle_sum_read (hC : ReadsCosine I)
    (hS : I.ext.GivesMeaning Heads.multipleAngleSum.sym (multipleAngleSumMeaning I.cos))
    {ρ : String → 𝕜} {a b z p : Expr} {N : ℕ} (hp : DefinedWithPowers I P ρ p) (hN : evalWithPowers I P ρ p = N)
    (ha : DefinedWithPowers I P ρ a) (hb : DefinedWithPowers I P ρ b) (hz : DefinedWithPowers I P ρ z) :
    DefinedWithPowers I P ρ (.multipleAngleSum a b z p) ∧
      evalWithPowers I P ρ (.multipleAngleSum a b z p) =
        (evalWithPowers I P ρ a + evalWithPowers I P ρ b * I.cos (evalWithPowers I P ρ z)) ^ N := by
  have h := hS [evalWithPowers I P ρ a, evalWithPowers I P ρ b, evalWithPowers I P ρ z, evalWithPowers I P ρ p]
  refine ⟨⟨⟨ha, hb, hz, hp, trivial⟩, h.2.2 ⟨N, hN.symm⟩⟩, h.1.trans ?_⟩
  change multipleAngleSumValue I.cos (evalWithPowers I P ρ a) (evalWithPowers I P ρ b) (evalWithPowers I P ρ z)
    (evalWithPowers I P ρ p) = _
  rw [hN, multiple_angle_sum_value_natCast hC.isCosine]

/-- **`osr1#multiple_angle_product_sum[y, m, z, n]` is `cos(y)^m cos(z)^n`** for natural numbers `m`
and `n`, wherever `y` and `z` have values. -/
theorem multiple_angle_product_sum_read (hC : ReadsCosine I)
    (hS : I.ext.GivesMeaning Heads.multipleAngleProductSum.sym (multipleAngleProductSumMeaning I.cos))
    {ρ : String → 𝕜} {y m z n : Expr} {M N : ℕ} (hm : DefinedWithPowers I P ρ m) (hM : evalWithPowers I P ρ m = M)
    (hn : DefinedWithPowers I P ρ n) (hN : evalWithPowers I P ρ n = N) (hy : DefinedWithPowers I P ρ y)
    (hz : DefinedWithPowers I P ρ z) :
    DefinedWithPowers I P ρ (.multipleAngleProductSum y m z n) ∧
      evalWithPowers I P ρ (.multipleAngleProductSum y m z n) =
        I.cos (evalWithPowers I P ρ y) ^ M * I.cos (evalWithPowers I P ρ z) ^ N := by
  have h := hS [evalWithPowers I P ρ y, evalWithPowers I P ρ m, evalWithPowers I P ρ z, evalWithPowers I P ρ n]
  refine ⟨⟨⟨hy, hm, hz, hn, trivial⟩, h.2.2 ⟨⟨M, hM.symm⟩, ⟨N, hN.symm⟩⟩⟩, h.1.trans ?_⟩
  change multipleAngleProductSumValue I.cos (evalWithPowers I P ρ y) (evalWithPowers I P ρ m) (evalWithPowers I P ρ z)
    (evalWithPowers I P ρ n) = _
  rw [hM, hN, multiple_angle_product_sum_value_natCast hC.isCosine]

/-- The angle of `sin z` or `cos z` is defined where `z` is, and it has the right cosine. -/
theorem cosine_angle_read (K : PowerDerivativeLaws I P) (hC : ReadsCosine I) {ρ : String → 𝕜} {o : UnaryOperation}
    {z w : Expr} (h : z.cosineAngle o = some w) (hd : DefinedWithPowers I P ρ (.app1 o z)) :
    DefinedWithPowers I P ρ w ∧ evalWithPowers I P ρ (.app1 o z) = I.cos (evalWithPowers I P ρ w) := by
  cases o with
  | sin =>
    obtain rfl := Option.some.inj h
    have h₀ : ((2 : ℤ) : 𝕜) ≠ 0 := Int.cast_ne_zero.2 (by decide)
    refine ⟨⟨hd, ⟨trivial, trivial⟩, trivial, trivial,
      .inl ⟨rfl, -1, I.toInt?_cast (-1), fun _ => h₀⟩⟩, ?_⟩
    have h₁ : P.pow ((2 : ℤ) : 𝕜) ((-1 : ℤ) : 𝕜) = 2⁻¹ := by
      rw [K.pow_int, zpow_neg_one, Int.cast_ofNat]
    change I.sin (evalWithPowers I P ρ z) =
      I.cos (evalWithPowers I P ρ z + ((-1 : ℤ) : 𝕜) * I.pi * P.pow ((2 : ℤ) : 𝕜) ((-1 : ℤ) : 𝕜))
    rw [h₁, hC.sin_eq, Int.cast_neg, Int.cast_one]
  | cos =>
    obtain rfl := Option.some.inj h
    exact ⟨hd, rfl⟩
  | _ => exact absurd h (by simp [Expr.cosineAngle])

theorem pow_var_nat (K : PowerDerivativeLaws I P) {ρ : String → 𝕜} {p : String} {N : ℕ} (hN : ρ p = N)
    (e : Expr) : evalWithPowers I P ρ (.pow e (.var p)) = evalWithPowers I P ρ e ^ N := by
  change P.pow (evalWithPowers I P ρ e) (ρ p) = _
  rw [hN, ← Int.cast_natCast, K.pow_int, zpow_natCast]

/-- **The sum for `e` is defined where `e` is, and it has the value of `e`.** -/
theorem multiple_angles_read {e s : Expr} (K : PowerDerivativeLaws I P) (hC : ReadsCosine I)
    (h₁ : e.isProduct = false →
      I.ext.GivesMeaning Heads.multipleAngleSum.sym (multipleAngleSumMeaning I.cos))
    (h₂ : e.isProduct = true →
      I.ext.GivesMeaning Heads.multipleAngleProductSum.sym (multipleAngleProductSumMeaning I.cos))
    {ρ : String → 𝕜} {ps : List String} (he : e.multipleAngles = some (s, ps))
    (hρ : ∀ p ∈ ps, ∃ N : ℕ, ρ p = N) (hd : DefinedWithPowers I P ρ e) :
    DefinedWithPowers I P ρ s ∧ evalWithPowers I P ρ s = evalWithPowers I P ρ e := by
  unfold Expr.multipleAngles at he
  split at he
  · rename_i o z p
    obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨N, hN⟩ := hρ p List.mem_cons_self
    obtain ⟨d₁, e₁⟩ := cosine_angle_read K hC hw hd.1
    obtain ⟨d₂, e₂⟩ := multiple_angle_sum_read (P := P) hC (h₁ rfl) (a := .int 0) (b := .int 1)
      (p := .var p) trivial hN trivial trivial d₁
    refine ⟨d₂, e₂.trans ?_⟩
    have h₀ : evalWithPowers I P ρ (.int 0) = 0 := Int.cast_zero
    have h₀' : evalWithPowers I P ρ (.int 1) = 1 := Int.cast_one
    rw [pow_var_nat K hN, e₁, h₀, h₀', zero_add, one_mul]
  · rename_i a b o z p
    obtain ⟨w, hw, he⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    obtain ⟨N, hN⟩ := hρ p List.mem_cons_self
    obtain ⟨d₁, e₁⟩ := cosine_angle_read K hC hw hd.1.2.2
    obtain ⟨d₂, e₂⟩ := multiple_angle_sum_read (P := P) hC (h₁ rfl) (p := .var p) trivial hN hd.1.1
      hd.1.2.1 d₁
    refine ⟨d₂, e₂.trans ?_⟩
    rw [pow_var_nat K hN, ← e₁]
    rfl
  · rename_i o y m o' z n
    split at he
    · rename_i v w hv hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj he)
      obtain ⟨M, hM⟩ := hρ m List.mem_cons_self
      obtain ⟨N, hN⟩ := hρ n (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨d₁, e₁⟩ := cosine_angle_read K hC hv hd.1.1
      obtain ⟨d₂, e₂⟩ := cosine_angle_read K hC hw hd.2.1
      obtain ⟨d₃, e₃⟩ := multiple_angle_product_sum_read (P := P) hC (h₂ rfl) (m := .var m)
        (n := .var n) trivial hM trivial hN d₁ d₂
      refine ⟨d₃, e₃.trans ?_⟩
      rw [← e₁, ← e₂, ← pow_var_nat K hM, ← pow_var_nat K hN]
      rfl
    · exact absurd he (by simp)
  · exact absurd he (by simp)

/-! ### Rules -/

section Rules

variable {r : CalculusRule} {e : Expr}

/-- The names of the exponents of `e`. -/
def angleExponents (e : Expr) : List String :=
  match e.multipleAngles with
  | some (_, ps) => ps
  | none => []

/-- The rule `r` is `∫ C e dx = ∫ C S dx`, where `S` is the sum for `e`, with conditions that
make the exponents of `e` natural numbers. -/
structure IsMultipleAngleRewriting (r : CalculusRule) (e : Expr) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", newIntegrand r)] := by rfl
  expansion : e.multipleAngles = some ((newIntegrand r).expandedFactor, angleExponents e) := by rfl
  factors : @List.isPerm _ instBEqOfDecidableEq r.body.factors
    ((newIntegrand r).cofactors.flatMap Expr.factors ++ e.factors) = true := by decide
  exponents : ((angleExponents e).all fun p =>
    naturalExponent r.conditions p && decide (p ≠ "x")) = true := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

theorem holdsAwayFromExcludedPointsWithPowers_of_multiple_angles (L : PolynomialLawsNearPoint I P) (hC : ReadsCosine I)
    (h₁ : e.isProduct = false →
      I.ext.GivesMeaning Heads.multipleAngleSum.sym (multipleAngleSumMeaning I.cos))
    (h₂ : e.isProduct = true →
      I.ext.GivesMeaning Heads.multipleAngleProductSum.sym (multipleAngleProductSumMeaning I.cos))
    (hr : IsMultipleAngleRewriting r e) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  have h : ReductionHoldsForAllExponents I P "x" r.conditions r.body (.var "I1") [("I1", newIntegrand r)] := by
    refine reductionHoldsForAllExponents_expand_factor (by decide) (e := e) ((@List.isPerm_iff _ instBEqOfDecidableEq _ _ _).1 hr.factors)
      fun env hc t hd => multiple_angles_read L.pow hC h₁ h₂ hr.expansion (fun p hp => ?_) hd
    obtain ⟨hp₁, hp₂⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.1 hr.exponents p hp)
    obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hp₁
    exact ⟨N, (Function.update_of_ne (of_decide_eq_true hp₂) _ _).trans hN⟩
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals]
  exact h

/-- **A rule that with a sum for `f(z)^p` or `(a + b f(z))^p` holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_multiple_angle_sum (e : Expr) (hr : IsMultipleAngleRewriting r e)
    (he : e.isProduct = false := by rfl) : r.HoldsForAllExponentsWithHeads [Heads.multipleAngleSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_multiple_angles (PolynomialLawsNearPoint.realWithHeads E) (reads_cosine_real E)
    (fun _ => hE Heads.multipleAngleSum (by simp) _ rfl)
    (fun h => absurd (he.symm.trans h) (by decide)) hr

/-- **A rule that with a sum for `f(z)^p` or `(a + b f(z))^p` holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_multiple_angle_sum (e : Expr) (hr : IsMultipleAngleRewriting r e)
    (he : e.isProduct = false := by rfl) : r.HoldsForAllExponentsWithHeads [Heads.multipleAngleSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_multiple_angles (PolynomialLawsNearPoint.complexWithHeads E) (reads_cosine_complex E)
    (fun _ => hE Heads.multipleAngleSum (by simp) _ rfl)
    (fun h => absurd (he.symm.trans h) (by decide)) hr

/-- **A rule that with a sum for `f(y)^m g(z)^n` holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_multiple_angle_product_sum (e : Expr) (hr : IsMultipleAngleRewriting r e)
    (he : e.isProduct = true := by rfl) : r.HoldsForAllExponentsWithHeads [Heads.multipleAngleProductSum] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleProductSum], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_multiple_angles (PolynomialLawsNearPoint.realWithHeads E) (reads_cosine_real E)
    (fun h => absurd (he.symm.trans h) (by decide))
    (fun _ => hE Heads.multipleAngleProductSum (by simp) _ rfl) hr

/-- **A rule that with a sum for `f(y)^m g(z)^n` holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_multiple_angle_product_sum (e : Expr) (hr : IsMultipleAngleRewriting r e)
    (he : e.isProduct = true := by rfl) : r.HoldsForAllExponentsWithHeads [Heads.multipleAngleProductSum] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleProductSum], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_multiple_angles (PolynomialLawsNearPoint.complexWithHeads E) (reads_cosine_complex E)
    (fun h => absurd (he.symm.trans h) (by decide))
    (fun _ => hE Heads.multipleAngleProductSum (by simp) _ rfl) hr

/-! ### Functions that are cosines of shifted angles -/

/-- The rule `r` is `∫ F^p G^q dx = ∫ S dx`, where `S` is the sum for `cos(Y)^p cos(Z)^q`.  Its
conditions say that `F` and `G` can be written as `cos Y` and `cos Z`, and that `p` and `q` are
natural numbers. -/
structure IsShiftedCosineProduct (r : CalculusRule) (F G Y Z : Expr) (p q : String) : Prop where
  shape : r.shape = .antiderivRec := by rfl
  x : r.x = "x" := by rfl
  body : r.body = .app2 .mul (.pow F (.var p)) (.pow G (.var q)) := by rfl
  result : r.result = .var "I1" := by rfl
  integrals : r.integrals = [("I1", .multipleAngleProductSum Y (.var p) Z (.var q))] := by rfl
  left : (r.conditions.any fun c => decide (c = .pred Heads.rewritesSymbol "x"
    (.cons F (.cons (.app1 .cos Y) .nil)) .nil)) = true := by decide
  right : (r.conditions.any fun c => decide (c = .pred Heads.rewritesSymbol "x"
    (.cons G (.cons (.app1 .cos Z) .nil)) .nil)) = true := by decide
  exponents : (naturalExponent r.conditions p && naturalExponent r.conditions q &&
    decide (p ≠ "x" ∧ q ≠ "x")) = true := by decide
  excluded : r.excluded = [] := by rfl
  offCutReal : r.offCutReal = [] := by rfl
  offCutComplex : r.offCutComplex = [] := by rfl

variable {F G Y Z : Expr} {p q : String}

theorem holdsAwayFromExcludedPointsWithPowers_of_shifted_cosine_product (L : PolynomialLawsNearPoint I P) (hC : ReadsCosine I)
    (hR : ReadsRewrites I)
    (hS : I.ext.GivesMeaning Heads.multipleAngleProductSum.sym (multipleAngleProductSumMeaning I.cos))
    (hr : IsShiftedCosineProduct r F G Y Z p q) : r.HoldsAwayFromExcludedPointsWithPowers I P := by
  obtain ⟨hpq, hx⟩ := (Bool.and_eq_true _ _).mp hr.exponents
  obtain ⟨hp, hq⟩ := (Bool.and_eq_true _ _).mp hpq
  obtain ⟨px, qx⟩ := of_decide_eq_true hx
  have h : ReductionHoldsForAllExponents I P "x" r.conditions
      (.app2 .mul (.pow F (.var p)) (.pow G (.var q))) (.var "I1")
      [("I1", .multipleAngleProductSum Y (.var p) Z (.var q))] := by
    refine reductionHoldsForAllExponents_of_eventually_same_value (by decide) fun env hc t hd => ?_
    obtain ⟨M, hM⟩ := exists_nat_of_natural_exponent L hc hp
    obtain ⟨N, hN⟩ := exists_nat_of_natural_exponent L hc hq
    have h₁ := hR _ _ (hc _ (mem_of_any hr.left)).2.2 t (hd.mono fun _ hv => hv.1.1)
    have h₂ := hR _ _ (hc _ (mem_of_any hr.right)).2.2 t (hd.mono fun _ hv => hv.2.1)
    filter_upwards [h₁, h₂] with v hv₁ hv₂
    have hM' : Function.update env "x" v p = M := (Function.update_of_ne px _ _).trans hM
    have hN' : Function.update env "x" v q = N := (Function.update_of_ne qx _ _).trans hN
    obtain ⟨d, e⟩ := multiple_angle_product_sum_read (P := P) hC hS (ρ := Function.update env "x" v)
      (y := Y) (m := .var p) (z := Z) (n := .var q) trivial hM' trivial hN' hv₁.1 hv₂.1
    refine ⟨d, ?_⟩
    have e₁ : evalWithPowers I P (Function.update env "x" v) F =
        I.cos (evalWithPowers I P (Function.update env "x" v) Y) := hv₁.2
    have e₂ : evalWithPowers I P (Function.update env "x" v) G =
        I.cos (evalWithPowers I P (Function.update env "x" v) Z) := hv₂.2
    rw [e, ← e₁, ← e₂, ← pow_var_nat L.pow hM', ← pow_var_nat L.pow hN']
    rfl
  simp only [CalculusRule.HoldsAwayFromExcludedPointsWithPowers, hr.excluded, CalculusRule.HoldsForIntegrandWithPowers, hr.shape, hr.x, hr.result]
  rw [hr.integrals, hr.body]
  exact h

/-- **A rule for powers of two functions that are cosines of shifted angles holds over ℝ.** -/
theorem holdsForAllExponentsWithHeads_real_of_shifted_cosine_product (F G Y Z : Expr) (p q : String)
    (hr : IsShiftedCosineProduct r F G Y Z p q) :
    r.HoldsForAllExponentsWithHeads [Heads.multipleAngleProductSum, Heads.rewrites] .real := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleProductSum, Heads.rewrites,
    Heads.rewritesSymbol], fun E hE => ?_⟩
  rw [hr.offCutReal]
  exact holdsAwayFromExcludedPointsWithPowers_of_shifted_cosine_product (PolynomialLawsNearPoint.realWithHeads E) (reads_cosine_real E)
    (reads_rewrites_real (List.mem_cons_of_mem _ List.mem_cons_self) hE)
    (hE Heads.multipleAngleProductSum (by simp) _ rfl) hr

/-- **A rule for powers of two functions that are cosines of shifted angles holds over ℂ.** -/
theorem holdsForAllExponentsWithHeads_complex_of_shifted_cosine_product (F G Y Z : Expr) (p q : String)
    (hr : IsShiftedCosineProduct r F G Y Z p q) :
    r.HoldsForAllExponentsWithHeads [Heads.multipleAngleProductSum, Heads.rewrites] .complex := by
  refine ⟨by simp [AllHeadsHaveMeaning, Heads.multipleAngleProductSum, Heads.rewrites,
    Heads.rewritesSymbol], fun E hE => ?_⟩
  rw [hr.offCutComplex]
  exact holdsAwayFromExcludedPointsWithPowers_of_shifted_cosine_product (PolynomialLawsNearPoint.complexWithHeads E) (reads_cosine_complex E)
    (reads_rewrites_complex (List.mem_cons_of_mem _ List.mem_cons_self) hE)
    (hE Heads.multipleAngleProductSum (by simp) _ rfl) hr

end Rules

end OSR.Toolkit

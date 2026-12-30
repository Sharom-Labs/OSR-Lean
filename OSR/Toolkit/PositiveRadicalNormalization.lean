module

public import OSR.FractionalPower.PrincipalValues.Statement
public import OSR.FractionalPower.Semantics
import OSR.Toolkit.Algebraic
import OSR.Toolkit.RealPowerValues
import OSR.Toolkit.WeightedIntegral

@[expose] public section
noncomputable section

/-! # Normalize one real radical by a positive constant

Normalizing the radicand by `|a|`, rather than by `a`, preserves its sign. The factor
extracted from the integral is constant, including at a zero of a square root in
its numerator. Multiplication and inversion around the radical need not be rearranged.
-/

namespace OSR.Toolkit.PositiveRadicalNormalization

open OSR OSR.Calculus OSR.FractionalPower Filter Topology

/-- The two written radical forms, whose domains in the real interpretation differ at zero. -/
inductive Radical where
  | squareRoot
  | fraction (num den : ℤ)

/-- The literal fractional exponent with a reciprocal denominator. -/
def fractionExpr (num den : ℤ) : Expr := .app2 .mul (.int num) (.pow (.int den) (.int (-1)))

/-- The radical's literal syntax, including the expression used for the cube-root order. -/
def Radical.apply : Radical → Expr → Expr
  | .squareRoot, F => .app2 .root F (.int 2)
  | .fraction num den, F => .pow F (fractionExpr num den)

/-- One occurrence under multiplication and reciprocal; the other factors are left in place. -/
inductive Context where
  | hole
  | left (context : Context) (right : Expr)
  | right (left : Expr) (context : Context)
  | reciprocal (context : Context)

/-- Fill the single occurrence with an expression. -/
def Context.fill : Context → Expr → Expr
  | .hole, F => F
  | .left C R, F => .app2 .mul (C.fill F) R
  | .right L C, F => .app2 .mul L (C.fill F)
  | .reciprocal C, F => .pow (C.fill F) (.int (-1))

/-- Move the positive scale out through the surrounding products and reciprocals. -/
def Context.factor : Context → Expr → Expr
  | .hole, K => K
  | .left C _, K | .right _ C, K => C.factor K
  | .reciprocal C, K => .pow (C.factor K) (.int (-1))

/-- The extracted weight depends on exactly the variables of the scale. -/
theorem factor_vars (C : Context) (K : Expr) : (C.factor K).varList = K.varList := by
  induction C <;> simp_all [Context.factor, Expr.varList]

local notation "I" => FieldInterpretation.real
local notation "P" => PowerExtension.real
local notation "val" => evalWithPowers I P
local notation "ok" => DefinedWithPowers I P

/-- A reciprocal is defined precisely when its operand is defined and nonzero. -/
theorem inv_ok (env : String → ℝ) (F : Expr) :
    ok env (.pow F (.int (-1))) ↔ ok env F ∧ val env F ≠ 0 := by
  constructor
  · rintro ⟨h, -, ⟨-, j, hj, h0⟩ | h0 | h0⟩
    · have hj' : (-1 : ℝ) = j := by
        have eq := (FieldInterpretation.toInt?_eq FieldInterpretation.real _ _).1 hj
        simpa [evalWithPowers] using eq
      exact ⟨h, h0 (by exact_mod_cast (show (j : ℝ) < 0 by rw [← hj']; norm_num))⟩
    · exact ⟨h, h0.ne'⟩
    · exact ⟨h, h0.1⟩
  · intro h
    exact ⟨h.1, trivial, .inr (.inr ⟨h.2, -1, by norm_num [evalWithPowers]⟩)⟩

/-- The written reciprocal evaluates to the inverse of its operand. -/
theorem inv_val (env : String → ℝ) (F : Expr) :
    val env (.pow F (.int (-1))) = (val env F)⁻¹ := by
  simp [evalWithPowers, PowerExtension.real, Real.rpow_neg_one]

/-- Definedness of the context implies definedness of the chosen factor. -/
theorem Context.defined_filler (C : Context) {env : String → ℝ} {F : Expr}
    (h : ok env (C.fill F)) : ok env F := by
  induction C with
  | hole => exact h
  | left _ _ ih => exact ih h.1
  | right _ _ ih => exact ih h.2
  | reciprocal _ ih => exact ih h.1

/-- Move a positive weight out through the surrounding products and inverses. -/
theorem Context.scaled (C : Context) {env : String → ℝ} {F H K : Expr}
    (hH : ok env H) (hK : ok env K) (hpos : 0 < val env K)
    (he : val env F = val env K * val env H) (hF : ok env (C.fill F)) :
    ok env (C.factor K) ∧ 0 < val env (C.factor K) ∧ ok env (C.fill H) ∧
      val env (C.fill F) = val env (C.factor K) * val env (C.fill H) := by
  induction C with
  | hole => exact ⟨hK, hpos, hH, he⟩
  | left C R ih =>
    obtain ⟨hF, hR⟩ : ok env (C.fill F) ∧ ok env R := hF
    obtain ⟨d, p, h, e⟩ := ih hF
    exact ⟨d, p, ⟨h, hR⟩, by change _ * _ = _ * (_ * _); rw [e, mul_assoc]; rfl⟩
  | right L C ih =>
    obtain ⟨hL, hF⟩ : ok env L ∧ ok env (C.fill F) := hF
    obtain ⟨d, p, h, e⟩ := ih hF
    exact ⟨d, p, ⟨hL, h⟩, by change _ * _ = _ * (_ * _); rw [e, mul_left_comm]; rfl⟩
  | reciprocal C ih =>
    have hin := (inv_ok _ _).1 hF
    obtain ⟨d, p, h, e⟩ := ih hin.1
    have hz : val env (C.fill H) ≠ 0 := right_ne_zero_of_mul (e ▸ hin.2)
    refine ⟨(inv_ok _ _).2 ⟨d, p.ne'⟩, ?_, (inv_ok _ _).2 ⟨h, hz⟩, ?_⟩
    · rw [Context.factor, inv_val]; exact inv_pos.mpr p
    · simp only [Context.factor, Context.fill, inv_val, e, mul_inv]

/-- The positive normalization uses the magnitude of the constant coefficient. -/
def scale (a : String) : Expr := .app1 .abs (.var a)

/-- Dividing by a positive scale does not change the sign of the source radicand. -/
def radicand (a : String) (F : Expr) : Expr := .app2 .mul F (.pow (scale a) (.int (-1)))

/-- A written fractional power has a nonzero denominator and nonintegral order. -/
def Radical.Valid : Radical → Prop
  | .squareRoot => True
  | .fraction num den => den ≠ 0 ∧ ¬ den ∣ num

instance (R : Radical) : Decidable R.Valid := by
  cases R <;> unfold Radical.Valid <;> infer_instance

private theorem radical_scaled (R : Radical) {env : String → ℝ} {a : String} {F : Expr}
    (hR : R.Valid) (ha : env a ≠ 0) (h : ok env (R.apply F)) :
    ok env (R.apply (radicand a F)) ∧ ok env (R.apply (scale a)) ∧
      0 < val env (R.apply (scale a)) ∧
      val env (R.apply F) = val env (R.apply (scale a)) * val env (R.apply (radicand a F)) := by
  have hp : 0 < |env a| := abs_pos.mpr ha
  have hs : val env (scale a) = |env a| := rfl
  have ds : ok env (scale a) := ⟨trivial, trivial⟩
  have de : val env (radicand a F) = val env F * |env a|⁻¹ := by
    simp [radicand, evalWithPowers, scale, FieldInterpretation.real, PowerExtension.real, Real.rpow_neg_one]
  have dF : ok env F := by cases R <;> exact h.1
  have dN : ok env (radicand a F) := ⟨dF, (inv_ok _ _).2 ⟨ds, hs ▸ hp.ne'⟩⟩
  have hsx : |env a| * (val env F * |env a|⁻¹) = val env F := by
    rw [mul_left_comm, mul_inv_cancel₀ hp.ne', mul_one]
  cases R with
  | squareRoot =>
    have hnon : 0 ≤ val env F := (real_root_defined_two_iff _).mp h.2.2
    have hn : 0 ≤ val env (radicand a F) := de ▸ mul_nonneg hnon (inv_nonneg.mpr hp.le)
    refine ⟨⟨dN, trivial, (real_root_defined_two_iff _).mpr hn⟩,
      ⟨ds, trivial, (real_root_defined_two_iff _).mpr hp.le⟩, Real.sqrt_pos.mpr hp, ?_⟩
    change Real.sqrt (val env F) = Real.sqrt |env a| * Real.sqrt (val env (radicand a F))
    rw [← Real.sqrt_mul hp.le, de, hsx]
  | fraction num den =>
    have he : val env (fractionExpr num den) = (num : ℝ) / den := by
      simp [fractionExpr, evalWithPowers, PowerExtension.real, Real.rpow_neg_one, div_eq_mul_inv]
    have hd : ok env (fractionExpr num den) := h.2.1
    have hdn : (den : ℝ) ≠ 0 := by exact_mod_cast hR.1
    have hi : ¬ ∃ j : ℤ, (num : ℝ) / den = j :=
      not_intCast_of_not_dvd num den (by field_simp) hR.2
    have ho : 0 < val env F := by
      rcases h.2.2 with ⟨-, j, hj, -⟩ | hpos | ⟨-, j, hj⟩
      · exact False.elim (hi ⟨j, he ▸ (FieldInterpretation.toInt?_eq _ _ _).1 hj⟩)
      · exact hpos
      · exact False.elim (hi ⟨j, he ▸ hj⟩)
    have hn : 0 < val env (radicand a F) := de ▸ mul_pos ho (inv_pos.mpr hp)
    refine ⟨⟨dN, hd, .inr (.inl hn)⟩, ⟨ds, hd, .inr (.inl (hs ▸ hp))⟩, ?_, ?_⟩
    · exact Real.rpow_pos_of_pos hp _
    · change (val env F) ^ (val env _) = |env a| ^ (val env _) * (val env (radicand a F)) ^ (val env _)
      rw [← Real.mul_rpow hp.le hn.le, de, hsx]

/-- Use a positive normalization in the residual with exactly the supplied selectors. -/
def normalized (r : CalculusRule) (cs : List Condition) (a : String) (R : Radical) (C : Context) (F : Expr) : CalculusRule :=
  {r with
    id := r.id ++ "PositiveRadicalScale"
    legacyId := none
    conditions := cs
    result := .app2 .mul (C.factor (R.apply (scale a))) (.var "I1")
    integrals := [("I1", C.fill (R.apply (radicand a F)))]
    excluded := []
    offCutReal := []
    offCutComplex := []}

/-- The sign-preserving normalization needs only that the scale be nonzero. -/
theorem normalized_holds_real {r : CalculusRule} {cs : List Condition} {a : String} {R : Radical} {C : Context} {F : Expr}
    (hr : r.shape = .antiderivRec ∧ r.x = "x") (ha : a ≠ "x" ∧ a ≠ "I1")
    (hm : .ne (.var a) (.int 0) ∈ cs) (hR : R.Valid) (hF : r.body = C.fill (R.apply F)) :
    (normalized r cs a R C F).HoldsOffAllCuts .real := by
  obtain ⟨hshape, hx⟩ := hr
  simp only [CalculusRule.HoldsOffAllCuts, normalized, hshape, hx, hF]
  have vars : (C.factor (R.apply (scale a))).varList = [a] := by
    rw [factor_vars]; cases R <;> simp [Radical.apply, fractionExpr, scale, Expr.varList]
  refine reductionHoldsForAllExponents_of_locally_constant_weight (by decide) (by simp [vars, ha.2.symm]) fun env hc t ht => ?_
  have hn : env a ≠ 0 := by simpa [evalWithPowers] using (hc _ hm).2.2
  have hnt : Function.update env "x" t a ≠ 0 := by simpa [Function.update_of_ne ha.1] using hn
  have hol := C.defined_filler ht
  obtain ⟨dH, dK, hp, he⟩ := radical_scaled R hR hnt hol
  obtain ⟨dk, -, dh, eq⟩ := C.scaled dH dK hp he ht
  refine ⟨dk, dh, eq, ?_⟩
  refine (hasDerivAt_const t (val env (C.factor (R.apply (scale a))))).congr_of_eventuallyEq (.of_forall fun v => ?_)
  apply evalWithPowers_congr
  intro n hn'
  rw [vars, List.mem_singleton] at hn'
  simp [hn', ha.1]

end OSR.Toolkit.PositiveRadicalNormalization
